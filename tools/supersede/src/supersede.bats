(* supersede -- the merge-queue runs that a newly requested group supersedes, picked and
   cancelled (bats-lang/repository-prototype#522; where it lives was decided in
   bats-lang/quire#729). Keyword: supersede.

   supersede REPOSITORY WORKFLOW QUEUE_REF GROUP_SHA is run when the merge queue requests the
   group whose ref is QUEUE_REF (refs/heads/gh-readonly-queue/<base>/pr-<N>-<40 hex>, the branch
   alone taken too) and whose head is
   GROUP_SHA: the merge_group event's head_ref and head_sha. With gh it lists the runs of
   WORKFLOW of event merge_group that are queued, then those in progress (100 of each), and
   cancels a run when all of these hold: it is queued or in progress; its head branch is a
   queue ref of pull request N; its head is another commit than GROUP_SHA; and its id is lower
   than the id of the requested group's own run, the highest id of a listed run whose head is
   GROUP_SHA. When no listed run has that head, nothing is cancelled. A cancel that fails (the
   run finished) is said and is not an error. It is the rule of quire's supersede.yml
   (quire#620), whose gh and jq shell it replaces, and it prints that shell's lines.

   The listing is parsed into types matched with case+: a run's status (run_status), its head
   (run_head) and its head branch (queue_ref, a parse, never a cut); the choice is decide, a
   function of the parsed runs alone.

   Exit status: 0 when both listings were read, whatever was cancelled; 1 when gh could not
   list the runs or wrote what is not a listing of runs, or QUEUE_REF is not a queue ref (a line
   that says which, and a line with the next step); 2 for arguments it does not take. *)

#include "share/atspre_staload.hats"

#use array as A
#use arith as AR
#use builder as B
#use env as E
#use json as J
#use list as L
#use process as P
#use result as R

(* ============================================================
   The types
   ============================================================ *)

(* The status of a listed run *)
#pub datatype run_status =
  | Status_queued
  | Status_in_progress
  | Status_other

(* The head of a listed run: the requested group's commit, or another *)
#pub datatype run_head =
  | Head_of_the_group
  | Head_of_another_group

(* A head branch: a merge-queue ref gh-readonly-queue/<base>/pr-<N>-<40 lowercase hex> with its
   pull request N (at most nine digits), or any other branch *)
#pub datavtype queue_ref =
  | Queue_ref of (int)
  | Not_a_queue_ref of ()

(* The listed runs, each its id, head branch, head and status, in the order listed *)
#pub datavtype run_list(int) =
  | Runs_end(0) of ()
  | {k:nat} Run_cons(k + 1) of (lint, queue_ref, run_head, run_status, run_list(k))

(* Ids of runs, in the order listed *)
#pub datavtype id_list(int) =
  | Ids_end(0) of ()
  | {k:nat} Id_cons(k + 1) of (lint, id_list(k))

(* What the rule decides: the requested group has no listed run; it has one (its id) and no run
   is superseded; or its run's id and the ids of the runs it supersedes *)
#pub datavtype decision =
  | No_group_run of ()
  | Nothing_superseded of (lint)
  | Superseded of (lint, [k:pos] id_list(k))

(* Why what gh run list answered is not a listing of runs: gh did not exit 0; it wrote more
   than 524288 bytes; or it wrote what its --json listing of runs rules out, whose first bytes
   (at most 200) are kept to be shown *)
#pub datavtype unreadable =
  | Gh_could_not_list of ()
  | Listing_too_long of ()
  | {l:agz}{n:nat | n <= 200} Listing_unexpected of ($A.arr(byte, l, 200), int n)

(* The runs of a JSON listing read, or a listing its --json rules out *)
#pub datavtype runs_read =
  | Runs_read of ([k:nat] run_list(k))
  | Runs_unexpected of ()

(* A listing of gh read: its runs, or why it is not a listing of runs *)
#pub datavtype listing =
  | Listing_read of ([k:nat] run_list(k))
  | Listing_unreadable of (unreadable)

(* How gh run list ended: it listed (its output fit), it did not exit 0, or its output did not fit *)
#pub datatype gh_answer =
  | Gh_listed
  | Gh_failed
  | Gh_too_long

(* The run of the requested group found in the listings: none, or the highest id of a run whose
   head is the group's *)
#pub datavtype found_run =
  | Found_no_run
  | Found_run of (lint)

(* A place in a text of stop bytes: none, or where (at most stop) *)
#pub datavtype place(int) =
  | {stop:int} No_place(stop) of ()
  | {stop:int}{at:nat | at <= stop} Place_at(stop) of (int at)

(* ============================================================
   Bytes
   ============================================================ *)

fun _literal_from {l:agz}{c:pos}{stop:nat | stop <= c}{i:nat | i <= stop}{literal_len:nat}{m:nat | m <= literal_len} .<literal_len - m>.
  (text: !$A.arr(byte, l, c), stop: int stop, i: int i, literal: string literal_len, literal_len: int literal_len, m: int m): bool =
  if m >= literal_len then true
  else if i >= stop then false
  else if byte2int0($A.get<byte>(text, i)) = char2int0(string_get_at(literal, m)) then _literal_from(text, stop, i + 1, literal, literal_len, m + 1)
  else false

(* The place after the literal when text[0, stop) has it at start, else none *)
#pub fn literal_at {l:agz}{c:pos}{stop:nat | stop <= c}{start:nat | start <= stop}{literal_len:pos}
  (text: !$A.arr(byte, l, c), stop: int stop, start: int start, literal: string literal_len): place(stop)

implement literal_at (text, stop, start, literal) = let
  val literal_len = g1u2i(string1_length(literal))
in
  if start + literal_len <= stop then
    (if _literal_from(text, stop, start, literal, literal_len, 0) then Place_at(start + literal_len) else No_place())
  else No_place()
end

(* Whether text[0, len) is the literal *)
#pub fn text_is {l:agz}{c:pos}{len:nat | len <= c}{literal_len:pos}
  (text: !$A.arr(byte, l, c), len: int len, literal: string literal_len): bool

implement text_is (text, len, literal) =
  case+ literal_at(text, len, 0, literal) of
  | ~Place_at(after) => after = len
  | ~No_place() => false

fn _digit (byte_value: int): bool = byte_value >= 48 && byte_value <= 57

fn _hex_digit (byte_value: int): bool = _digit(byte_value) || (byte_value >= 97 && byte_value <= 102)

(* The end of the run of decimal digits (or, when hex, lowercase hexadecimal digits) that starts at i *)
fun _digits_run {l:agz}{c:pos}{stop:nat | stop <= c}{i:nat | i <= stop} .<stop - i>.
  (text: !$A.arr(byte, l, c), stop: int stop, i: int i, hex: bool): [j:nat | i <= j; j <= stop] int j =
  if i >= stop then i
  else let
    val byte_value = byte2int0($A.get<byte>(text, i))
  in
    if (if hex then _hex_digit(byte_value) else _digit(byte_value)) then _digits_run(text, stop, i + 1, hex) else i
  end

(* The end of the run of decimal digits that starts at i of text[0, stop) *)
#pub fn digits_end {l:agz}{c:pos}{stop:nat | stop <= c}{i:nat | i <= stop}
  (text: !$A.arr(byte, l, c), stop: int stop, i: int i): [j:nat | i <= j; j <= stop] int j

implement digits_end (text, stop, i) = _digits_run(text, stop, i, false)

(* The first place at or after i of text[0, stop) whose byte is wanted, else stop *)
fun _byte_run {l:agz}{c:pos}{stop:nat | stop <= c}{i:nat | i <= stop} .<stop - i>.
  (text: !$A.arr(byte, l, c), stop: int stop, i: int i, wanted: int): [j:nat | i <= j; j <= stop] int j =
  if i >= stop then stop
  else if byte2int0($A.get<byte>(text, i)) = wanted then i
  else _byte_run(text, stop, i + 1, wanted)

(* The first place at or after i of text[0, stop) whose byte is wanted, else stop *)
#pub fn byte_from {l:agz}{c:pos}{stop:nat | stop <= c}{i:nat | i <= stop}
  (text: !$A.arr(byte, l, c), stop: int stop, i: int i, wanted: int): [j:nat | i <= j; j <= stop] int j

implement byte_from (text, stop, i, wanted) = _byte_run(text, stop, i, wanted)

(* The last place of a slash in text[floor, j) of a text of stop bytes, else none *)
fun _last_slash {l:agz}{c:pos}{stop:nat | stop <= c}{floor:nat}{j:nat | floor <= j; j <= stop} .<j - floor>.
  (text: !$A.arr(byte, l, c), stop: int stop, floor: int floor, j: int j): place(stop - 1) =
  if j <= floor then No_place()
  else if byte2int0($A.get<byte>(text, j - 1)) = 47 then Place_at(j - 1)
  else _last_slash(text, stop, floor, j - 1)

(* The number whose decimal digits are text[i, stop), after the value of the digits before *)
fun _number {l:agz}{c:pos}{stop:nat | stop <= c}{i:nat | i <= stop} .<stop - i>.
  (text: !$A.arr(byte, l, c), stop: int stop, i: int i, value: lint): lint =
  if i >= stop then value
  else _number(text, stop, i + 1, value * 10L + g0int2int_int_lint(byte2int0($A.get<byte>(text, i)) - 48))

(* text[i, stop) appended to out *)
fun _put_cells {l:agz}{c:pos}{stop:nat | stop <= c}{i:nat | i <= stop}{m:nat | m + (stop - i) <= 524288} .<stop - i>.
  (text: !$A.arr(byte, l, c), i: int i, stop: int stop, out: !$B.builder(m) >> $B.builder(m + (stop - i))): void =
  if i >= stop then ()
  else let
    val () = $B.put_char(out, $AR.low_byte(byte2int0($A.get<byte>(text, i))))
  in _put_cells(text, i + 1, stop, out) end

(* text[i, stop) to standard output, or to standard error when to_error *)
fun _print_cells {l:agz}{c:pos}{stop:nat | stop <= c}{i:nat | i <= stop} .<stop - i>.
  (text: !$A.arr(byte, l, c), i: int i, stop: int stop, to_error: bool): void =
  if i >= stop then ()
  else let
    val character = int2char0(byte2int0($A.get<byte>(text, i)))
    val () = if to_error then prerr_char(character) else print_char(character)
  in _print_cells(text, i + 1, stop, to_error) end

(* text[i, stop) to standard output *)
#pub fn print_text {l:agz}{c:pos}{stop:nat | stop <= c}{i:nat | i <= stop}
  (text: !$A.arr(byte, l, c), i: int i, stop: int stop): void

implement print_text (text, i, stop) = _print_cells(text, i, stop, false)

(* text[i, stop) to standard error *)
#pub fn prerr_text {l:agz}{c:pos}{stop:nat | stop <= c}{i:nat | i <= stop}
  (text: !$A.arr(byte, l, c), i: int i, stop: int stop): void

implement prerr_text (text, i, stop) = _print_cells(text, i, stop, true)

(* The digits of id from the place (a power of ten, places of them) down, the zeros before the
   first other digit left out *)
fun _put_digits {m:nat}{places:nat | m + places <= 524288} .<places>.
  (out: !$B.builder(m) >> [after:nat | after <= m + places] $B.builder(after), id: lint, place: lint, places: int places, started: bool): void =
  if places <= 0 then ()
  else let
    val digit = g0int2int_lint_int((id / place) % 10L)
    val now = started || digit > 0 || places = 1
  in
    if now then let
      val () = $B.put_char(out, $AR.low_byte(48 + digit))
    in _put_digits(out, id, place / 10L, places - 1, true) end
    else _put_digits(out, id, place / 10L, places - 1, false)
  end

(* A run id (at most 18 digits) in decimal *)
#pub fn id_text (id: lint): [l:agz][k:nat | k <= 18] @($A.arr(byte, l, 524288), int k)

implement id_text (id) = let
  var out : $B.builder(0) = $B.create()
  val () = _put_digits(out, id, 100000000000000000L, 18, false)
  val @(digits, length) = $B.to_arr(out)
in @(digits, length) end

(* A run id to standard output *)
#pub fn print_id (id: lint): void

implement print_id (id) = let
  val @(digits, length) = id_text(id)
  val () = print_text(digits, 0, length)
in $A.free<byte>(digits) end

(* ============================================================
   The queue ref
   ============================================================ *)

(* text[start, stop) parsed as a head branch: Queue_ref of its pull request when it is
   gh-readonly-queue/<base>/pr-<N>-<sha>, with a base of at least one byte, N of one to nine
   digits and the sha of 40 lowercase hexadecimal digits, or that branch after refs/heads/ (the
   merge_group event's head_ref is the full ref, gh run list's headBranch the branch, #1004);
   else Not_a_queue_ref *)
#pub fn parse_queue_ref {l:agz}{c:pos}{stop:nat | stop <= c}{start:nat | start <= stop}
  (text: !$A.arr(byte, l, c), start: int start, stop: int stop): queue_ref

(* The queue ref whose pull request's digits start at number_start of text[0, stop) *)
fn _queue_ref_from {l:agz}{c:pos}{stop:nat | stop <= c}{number_start:nat | number_start <= stop}
  (text: !$A.arr(byte, l, c), stop: int stop, number_start: int number_start): queue_ref = let
  val number_end = digits_end(text, stop, number_start)
in
  if number_end = number_start then Not_a_queue_ref()
  else if number_end - number_start > 9 then Not_a_queue_ref()
  else if number_end >= stop then Not_a_queue_ref()
  else if byte2int0($A.get<byte>(text, number_end)) <> 45 then Not_a_queue_ref()
  else if _digits_run(text, stop, number_end + 1, true) = stop && stop - (number_end + 1) = 40 then
    Queue_ref(g0int2int_lint_int(_number(text, number_end, number_start, 0L)))
  else Not_a_queue_ref()
end

(* The queue ref of text[0, stop) whose base starts at base_start: its last slash ends the base *)
fn _queue_ref_after_base {l:agz}{c:pos}{stop:nat | stop <= c}{base_start:nat | base_start <= stop}
  (text: !$A.arr(byte, l, c), stop: int stop, base_start: int base_start): queue_ref =
  case+ _last_slash(text, stop, base_start, stop) of
  | ~No_place() => Not_a_queue_ref()
  | ~Place_at(slash) =>
    if slash <= base_start then Not_a_queue_ref()
    else
      (case+ literal_at(text, stop, slash + 1, "pr-") of
       | ~No_place() => Not_a_queue_ref()
       | ~Place_at(number_start) => _queue_ref_from(text, stop, number_start))

(* The queue ref of text[branch_start, stop), the branch without refs/heads/ *)
fn _queue_ref_of_branch {l:agz}{c:pos}{stop:nat | stop <= c}{branch_start:nat | branch_start <= stop}
  (text: !$A.arr(byte, l, c), stop: int stop, branch_start: int branch_start): queue_ref =
  case+ literal_at(text, stop, branch_start, "gh-readonly-queue/") of
  | ~No_place() => Not_a_queue_ref()
  | ~Place_at(base_start) => _queue_ref_after_base(text, stop, base_start)

implement parse_queue_ref (text, start, stop) =
  case+ literal_at(text, stop, start, "refs/heads/") of
  | ~No_place() => _queue_ref_of_branch(text, stop, start)
  | ~Place_at(branch_start) => _queue_ref_of_branch(text, stop, branch_start)

(* ============================================================
   The listing
   ============================================================ *)

(* The text of the field key, a JSON string or number, appended to the empty builder: whether
   the object has the field, its value is a string or a number, and it has at most 4096 bytes *)
fun _field {size:nat}{key_len:pos} .<size>.
  (fields: !$J.json_entries(size), key: string key_len, out: !$B.builder(0) >> $B.builder_v): bool =
  case+ fields of
  | $J.json_entries_nil() => false
  | $J.json_entries_cons(field_key, field_key_len, value, rest) =>
    if text_is(field_key, field_key_len, key) then
      (case+ value of
       | $J.json_str(text, text_len) =>
         if text_len <= 4096 then let val () = _put_cells(text, 0, text_len, out) in true end else false
       | $J.json_num(text, text_len, _) =>
         if text_len <= 4096 then let val () = _put_cells(text, 0, text_len, out) in true end else false
       | $J.json_null() => false
       | $J.json_bool(_) => false
       | $J.json_arr(_) => false
       | $J.json_obj(_) => false)
    else _field(rest, key, out)

fn _free_ref (branch: queue_ref): void =
  case+ branch of
  | ~Queue_ref(_) => ()
  | ~Not_a_queue_ref() => ()

fun _free_runs {k:nat} .<k>. (runs: run_list(k)): void =
  case+ runs of
  | ~Runs_end() => ()
  | ~Run_cons(_, branch, _, _, rest) => let
      val () = _free_ref(branch)
    in _free_runs(rest) end

(* Whether text[0, len) is the bytes of sha[sha_start, sha_stop) *)
fun _same_from {l,sha_l:agz}{c,sha_c:pos}{len:nat | len <= c}{sha_start,sha_stop:nat | sha_start <= sha_stop; sha_stop <= sha_c; sha_stop - sha_start == len}{i:nat | i <= len} .<len - i>.
  (text: !$A.arr(byte, l, c), len: int len, sha: !$A.arr(byte, sha_l, sha_c), sha_start: int sha_start, sha_stop: int sha_stop, i: int i): bool =
  if i >= len then true
  else if byte2int0($A.get<byte>(text, i)) = byte2int0($A.get<byte>(sha, sha_start + i)) then _same_from(text, len, sha, sha_start, sha_stop, i + 1)
  else false

(* The run of the fields' texts, before the runs read after it, when the object has the four
   fields (complete) *)
fn _read_run {k:nat}{id_l,branch_l,head_l,status_l,sha_l:agz}{sha_c:pos}{sha_start,sha_stop:nat | sha_start <= sha_stop; sha_stop <= sha_c}
  {id_len,branch_len,head_len,status_len:nat | id_len <= 524288; branch_len <= 524288; head_len <= 524288; status_len <= 524288}
  (complete: bool, id_cells: !$A.arr(byte, id_l, 524288), id_len: int id_len, branch_cells: !$A.arr(byte, branch_l, 524288), branch_len: int branch_len,
   head_cells: !$A.arr(byte, head_l, 524288), head_len: int head_len, status_cells: !$A.arr(byte, status_l, 524288), status_len: int status_len,
   runs: run_list(k), sha: !$A.arr(byte, sha_l, sha_c), sha_start: int sha_start, sha_stop: int sha_stop): runs_read =
  if ~complete then let
    val () = _free_runs(runs)
  in Runs_unexpected() end
  else if id_len > 0 && id_len <= 18 && digits_end(id_cells, id_len, 0) = id_len then let
    val head = (if head_len = sha_stop - sha_start then
                  (if _same_from(head_cells, head_len, sha, sha_start, sha_stop, 0) then Head_of_the_group() else Head_of_another_group())
                else Head_of_another_group()): run_head
    val status = (if text_is(status_cells, status_len, "queued") then Status_queued()
                  else if text_is(status_cells, status_len, "in_progress") then Status_in_progress()
                  else Status_other()): run_status
  in Runs_read(Run_cons(_number(id_cells, id_len, 0, 0L), parse_queue_ref(branch_cells, 0, branch_len), head, status, runs)) end
  else let
    val () = _free_runs(runs)
  in Runs_unexpected() end

(* The run of the object whose fields are given, before the runs read after it; a field it lacks
   makes the listing one its --json rules out *)
fn _run_cons {size:nat}{k:nat}{sha_l:agz}{sha_c:pos}{sha_start,sha_stop:nat | sha_start <= sha_stop; sha_stop <= sha_c}
  (fields: !$J.json_entries(size), runs: run_list(k), sha: !$A.arr(byte, sha_l, sha_c), sha_start: int sha_start, sha_stop: int sha_stop): runs_read = let
  var id_builder : $B.builder(0) = $B.create()
  var branch_builder : $B.builder(0) = $B.create()
  var head_builder : $B.builder(0) = $B.create()
  var status_builder : $B.builder(0) = $B.create()
  val has_id = _field(fields, "databaseId", id_builder)
  val has_branch = _field(fields, "headBranch", branch_builder)
  val has_head = _field(fields, "headSha", head_builder)
  val has_status = _field(fields, "status", status_builder)
  val @(id_cells, id_len) = $B.to_arr(id_builder)
  val @(branch_cells, branch_len) = $B.to_arr(branch_builder)
  val @(head_cells, head_len) = $B.to_arr(head_builder)
  val @(status_cells, status_len) = $B.to_arr(status_builder)
  val read = _read_run(has_id && has_branch && has_head && has_status, id_cells, id_len, branch_cells, branch_len,
    head_cells, head_len, status_cells, status_len, runs, sha, sha_start, sha_stop)
  val () = $A.free<byte>(id_cells)
  val () = $A.free<byte>(branch_cells)
  val () = $A.free<byte>(head_cells)
  val () = $A.free<byte>(status_cells)
in read end

fun _runs_of {size:nat}{sha_l:agz}{sha_c:pos}{sha_start,sha_stop:nat | sha_start <= sha_stop; sha_stop <= sha_c} .<size>.
  (items: !$J.json_list(size), sha: !$A.arr(byte, sha_l, sha_c), sha_start: int sha_start, sha_stop: int sha_stop): runs_read =
  case+ items of
  | $J.json_list_nil() => Runs_read(Runs_end())
  | $J.json_list_cons(item, rest) =>
    (case+ item of
     | $J.json_obj(fields) =>
       (case+ _runs_of(rest, sha, sha_start, sha_stop) of
        | ~Runs_read(runs) => _run_cons(fields, runs, sha, sha_start, sha_stop)
        | ~Runs_unexpected() => Runs_unexpected())
     | $J.json_null() => Runs_unexpected()
     | $J.json_bool(_) => Runs_unexpected()
     | $J.json_num(_, _, _) => Runs_unexpected()
     | $J.json_str(_, _) => Runs_unexpected()
     | $J.json_arr(_) => Runs_unexpected())

fn _listing_of_root {size:nat}{sha_l:agz}{sha_c:pos}{sha_start,sha_stop:nat | sha_start <= sha_stop; sha_stop <= sha_c}
  (root: !$J.json(size), sha: !$A.arr(byte, sha_l, sha_c), sha_start: int sha_start, sha_stop: int sha_stop): runs_read =
  case+ root of
  | $J.json_arr(items) => _runs_of(items, sha, sha_start, sha_stop)
  | $J.json_null() => Runs_unexpected()
  | $J.json_bool(_) => Runs_unexpected()
  | $J.json_num(_, _, _) => Runs_unexpected()
  | $J.json_str(_, _) => Runs_unexpected()
  | $J.json_obj(_) => Runs_unexpected()

fun _copy_cells {l,to_l:agz}{c,to_c:pos}{len:nat | len <= c; len <= to_c}{i:nat | i <= len} .<len - i>.
  (text: !$A.arr(byte, l, c), copy: !$A.arr(byte, to_l, to_c), len: int len, i: int i): void =
  if i >= len then ()
  else let
    val () = $A.set<byte>(copy, i, $A.get<byte>(text, i))
  in _copy_cells(text, copy, len, i + 1) end

(* text[0, len), what gh run list --json databaseId,headBranch,headSha,status wrote, read as a
   listing; a run's head is the group's when it is the bytes of sha[sha_start, sha_stop) *)
#pub fn listing_of_text {l,sha_l:agz}{c,sha_c:pos}{len:nat | len <= c; len <= 524288}{sha_start,sha_stop:nat | sha_start <= sha_stop; sha_stop <= sha_c}
  (text: !$A.arr(byte, l, c), len: int len, sha: !$A.arr(byte, sha_l, sha_c), sha_start: int sha_start, sha_stop: int sha_stop): listing

(* What gh wrote, text[0, len), refused: its first bytes kept *)
fn _unexpected {l:agz}{c:pos}{len:nat | len <= c} (text: !$A.arr(byte, l, c), len: int len): listing = let
  val shown = (if len <= 200 then len else 200): [n:nat | n <= 200; n <= len] int n
  val first = $A.alloc<byte>(200)
  val () = _copy_cells(text, first, shown, 0)
in Listing_unreadable(Listing_unexpected(first, shown)) end

implement listing_of_text (text, len, sha, sha_start, sha_stop) =
  if len <= 0 then _unexpected(text, 0)
  else let
    val exact = $A.alloc<byte>(len)
    val () = _copy_cells(text, exact, len, 0)
    val @(frozen, view) = $A.freeze<byte>(exact)
    val read =
      (case+ $J.parse_text(view, len) of
       | ~$R.ok(root) => let
           val runs = _listing_of_root(root, sha, sha_start, sha_stop)
           val () = $J.json_free(root)
         in
           case+ runs of
           | ~Runs_read(read) => Listing_read(read)
           | ~Runs_unexpected() => _unexpected(text, len)
         end
       | ~$R.err(failure) => let
           val _ = $J.parse_error_pos(failure)
         in _unexpected(text, len) end): listing
    val () = $A.drop<byte>(frozen, view)
    val () = $A.free<byte>($A.thaw<byte>(frozen))
  in read end

(* ============================================================
   The rule
   ============================================================ *)

fn _is_live (status: run_status): bool =
  case+ status of
  | Status_queued() => true
  | Status_in_progress() => true
  | Status_other() => false

fn _is_of (branch: queue_ref, pull_request: int): bool =
  case+ branch of
  | ~Queue_ref(number) => number = pull_request
  | ~Not_a_queue_ref() => false

fn _is_another (head: run_head): bool =
  case+ head of
  | Head_of_the_group() => false
  | Head_of_another_group() => true

(* The run found, or the run of the id when it is higher *)
fn _higher (found: found_run, id: lint): found_run =
  case+ found of
  | ~Found_no_run() => Found_run(id)
  | ~Found_run(other) => Found_run(if id > other then id else other)

(* The highest id of a run whose head is the group's, else found *)
fun _group_run {k:nat} .<k>. (runs: !run_list(k), found: found_run): found_run =
  case+ runs of
  | Runs_end() => found
  | Run_cons(id, _, head, _, rest) =>
    if _is_another(head) then _group_run(rest, found)
    else _group_run(rest, _higher(found, id))

(* The runs the group's run (its id) supersedes, in the order listed, and how many *)
fun _superseded {k:nat} .<k>. (runs: run_list(k), pull_request: int, group_run: lint): [j:nat] @(id_list(j), int j) =
  case+ runs of
  | ~Runs_end() => @(Ids_end(), 0)
  | ~Run_cons(id, branch, head, status, rest) => let
      val of_the_pull_request = _is_of(branch, pull_request)
      val chosen = _is_live(status) && of_the_pull_request && _is_another(head) && id < group_run
      val @(later, count) = _superseded(rest, pull_request, group_run)
    in
      if chosen then @(Id_cons(id, later), count + 1) else @(later, count)
    end

(* The rule, on the listed runs and the requested group's pull request *)
#pub fn decide {k:nat} (runs: run_list(k), pull_request: int): decision

implement decide (runs, pull_request) =
  case+ _group_run(runs, Found_no_run()) of
  | ~Found_no_run() => let
      val () = _free_runs(runs)
    in No_group_run() end
  | ~Found_run(group_run) => let
      val @(ids, count) = _superseded(runs, pull_request, group_run)
    in
      if count > 0 then Superseded(group_run, ids)
      else let
        val ~Ids_end() = ids
      in Nothing_superseded(group_run) end
    end

(* ============================================================
   Running gh
   ============================================================ *)

(* An argument of a text of the program *)
#pub fn arg_text {text_len:nat | text_len <= 4096} (text: string text_len): $P.arg_entry

implement arg_text (text) = let
  var out : $B.builder(0) = $B.create()
  val () = $B.bput(out, text)
  val @(cells, length) = $B.to_arr(out)
in @(cells, length) end

(* An argument of the text leading and the bytes text[start, stop) after it *)
#pub fn arg_cells {leading_len:nat | leading_len <= 4096}{l:agz}{c:pos}{start,stop:nat | start <= stop; stop <= c; stop - start <= 4096}
  (leading: string leading_len, text: !$A.arr(byte, l, c), start: int start, stop: int stop): $P.arg_entry

implement arg_cells (leading, text, start, stop) = let
  var out : $B.builder(0) = $B.create()
  val () = $B.bput(out, leading)
  val () = _put_cells(text, start, stop, out)
  val @(cells, length) = $B.to_arr(out)
in @(cells, length) end

fun _print_chunks {count:nat} .<count>. (chunks: $B.rope_sized_list(count), show: bool): void =
  case+ chunks of
  | ~$B.rope_sized_nil() => ()
  | ~$B.rope_sized_cons(chunk, used, rest) => let
      val () = if show then print_text(chunk, 0, used) else ()
      val () = $A.free<byte>(chunk)
    in _print_chunks(rest, show) end

(* A program on PATH run with the arguments: whether it exited 0. Its standard output is printed
   when show, else dropped; a run that did not exit 0 prints process's one message for how it
   ended. *)
#pub fn run_ok {program_len:nat | program_len < 4096}
  (program: string program_len, arguments: $L.listv($P.arg_entry), show: bool): bool

implement run_ok (program, arguments, show) =
  case+ $P.run_or_fail(program, arguments) of
  | ~$R.ok(output) => let
      val () = _print_chunks($B.sized_rope_chunks(output), show)
    in true end
  | ~$R.err(failure) => let
      val () = _print_chunks($B.sized_rope_chunks($P.run_failure_message(failure)), true)
    in false end

(* The chunks appended to out: whether they all fit *)
fun _into {count:nat}{m:nat | m <= 524288} .<count>.
  (chunks: $B.rope_sized_list(count), out: !$B.builder(m) >> $B.builder_v): bool =
  case+ chunks of
  | ~$B.rope_sized_nil() => true
  | ~$B.rope_sized_cons(chunk, used, rest) =>
    if $B.length(out) + used > 524288 then let
      val () = $A.free<byte>(chunk)
      val () = $B.rope_sized_list_free(rest)
    in false end
    else let
      val () = _put_cells(chunk, 0, used, out)
      val () = $A.free<byte>(chunk)
    in _into(rest, out) end

(* gh run with the arguments, its standard output appended to out: how it ended (when it did not
   exit 0, process's message is printed) *)
fn _gh_into (arguments: $L.listv($P.arg_entry), out: !$B.builder(0) >> $B.builder_v): gh_answer =
  case+ $P.run_or_fail("gh", arguments) of
  | ~$R.ok(output) => (if _into($B.sized_rope_chunks(output), out) then Gh_listed() else Gh_too_long())
  | ~$R.err(failure) => let
      val () = _print_chunks($B.sized_rope_chunks($P.run_failure_message(failure)), true)
    in Gh_failed() end

(* The arguments of supersede: argv[0], the repository, the workflow, the queue ref and the
   group's sha, each followed by a zero byte, in args[0, count) *)
vtypedef arguments_of (l:addr) = $A.arr(byte, l, 4096)

(* The listing gh's answer is: its output text[0, len) read when it listed, else why not *)
fn _listing_of_answer {l,sha_l:agz}{len:nat | len <= 524288}{sha_c:pos}{sha_start,sha_stop:nat | sha_start <= sha_stop; sha_stop <= sha_c}
  (answer: gh_answer, text: !$A.arr(byte, l, 524288), len: int len, sha: !$A.arr(byte, sha_l, sha_c), sha_start: int sha_start, sha_stop: int sha_stop): listing =
  case+ answer of
  | Gh_listed() => listing_of_text(text, len, sha, sha_start, sha_stop)
  | Gh_failed() => Listing_unreadable(Gh_could_not_list())
  | Gh_too_long() => Listing_unreadable(Listing_too_long())

(* The listing of the runs of the status, read *)
fn _listing {l:agz}{repository_start,repository_stop,workflow_start,workflow_stop,sha_start,sha_stop:nat |
    repository_start <= repository_stop; workflow_start <= workflow_stop; sha_start <= sha_stop;
    repository_stop <= 4096; workflow_stop <= 4096; sha_stop <= 4096}{status_len:nat | status_len <= 4096}
  (args: !arguments_of(l), repository_start: int repository_start, repository_stop: int repository_stop,
   workflow_start: int workflow_start, workflow_stop: int workflow_stop, sha_start: int sha_start, sha_stop: int sha_stop,
   status: string status_len): listing = let
  val arguments =
    $L.list_vt_cons(arg_text("run"), $L.list_vt_cons(arg_text("list"),
    $L.list_vt_cons(arg_text("--repo"), $L.list_vt_cons(arg_cells("", args, repository_start, repository_stop),
    $L.list_vt_cons(arg_text("--workflow"), $L.list_vt_cons(arg_cells("", args, workflow_start, workflow_stop),
    $L.list_vt_cons(arg_text("--event"), $L.list_vt_cons(arg_text("merge_group"),
    $L.list_vt_cons(arg_text("--status"), $L.list_vt_cons(arg_text(status),
    $L.list_vt_cons(arg_text("--limit"), $L.list_vt_cons(arg_text("100"),
    $L.list_vt_cons(arg_text("--json"), $L.list_vt_cons(arg_text("databaseId,headBranch,headSha,status"),
    $L.list_vt_nil()))))))))))))))
  var out : $B.builder(0) = $B.create()
  val answer = _gh_into(arguments, out)
  val @(text, len) = $B.to_arr(out)
  val read = _listing_of_answer(answer, text, len, args, sha_start, sha_stop)
  val () = $A.free<byte>(text)
in read end

fun _append {j,k:nat} .<j>. (first: run_list(j), second: run_list(k)): run_list(j + k) =
  case+ first of
  | ~Runs_end() => second
  | ~Run_cons(id, branch, head, status, rest) => Run_cons(id, branch, head, status, _append(rest, second))

fn _print_group_run (pull_request: int, group_run: lint): void = let
  val () = print! ("of pull request #", pull_request, " (requested group run ")
  val () = print_id(group_run)
in println! (")") end

(* gh run cancel of each id *)
fun _cancel_each {k:nat}{l:agz}{repository_start,repository_stop:nat | repository_start <= repository_stop; repository_stop <= 4096} .<k>.
  (ids: id_list(k), args: !arguments_of(l), repository_start: int repository_start, repository_stop: int repository_stop,
   pull_request: int, group_run: lint): void =
  case+ ids of
  | ~Ids_end() => ()
  | ~Id_cons(id, rest) => let
      val @(digits, length) = id_text(id)
      val cancelled = run_ok("gh", $L.list_vt_cons(arg_text("run"), $L.list_vt_cons(arg_text("cancel"),
        $L.list_vt_cons(@(digits, length), $L.list_vt_cons(arg_text("--repo"),
        $L.list_vt_cons(arg_cells("", args, repository_start, repository_stop), $L.list_vt_nil()))))), false)
      val () =
        if cancelled then let
          val () = print! ("Cancelled superseded run ")
          val () = print_id(id)
          val () = print! (" ")
        in _print_group_run(pull_request, group_run) end
        else let
          val () = print! ("Could not cancel run ")
          val () = print_id(id)
        in println! (" (already finished?)") end
    in _cancel_each(rest, args, repository_start, repository_stop, pull_request, group_run) end

(* The rule on both listings, and its cancels *)
fn _act {k:nat}{l:agz}{repository_start,repository_stop,workflow_start,workflow_stop,sha_start,sha_stop:nat |
    repository_start <= repository_stop; workflow_start <= workflow_stop; sha_start <= sha_stop;
    repository_stop <= 4096; workflow_stop <= 4096; sha_stop <= 4096}
  (runs: run_list(k), pull_request: int, args: !arguments_of(l), repository_start: int repository_start, repository_stop: int repository_stop,
   workflow_start: int workflow_start, workflow_stop: int workflow_stop, sha_start: int sha_start, sha_stop: int sha_stop): void =
  case+ decide(runs, pull_request) of
  | ~No_group_run() => let
      val () = print! ("No ")
      val () = print_text(args, workflow_start, workflow_stop)
      val () = print! (" run for the requested group ")
      val () = print_text(args, sha_start, sha_stop)
    in println! (": nothing is cancelled") end
  | ~Nothing_superseded(group_run) => let
      val () = print! ("No superseded run ")
    in _print_group_run(pull_request, group_run) end
  | ~Superseded(group_run, ids) =>
    _cancel_each(ids, args, repository_start, repository_stop, pull_request, group_run)

(* A listing that is not one, said with what to do: when gh did not exit 0, process's message with
   gh's standard error and its next step are above *)
fn _say_unreadable (which: string, reason: unreadable): void =
  case+ reason of
  | ~Gh_could_not_list() =>
    println! ("supersede: ", which, ": gh could not list the runs, as its message above says: nothing is cancelled")
  | ~Listing_too_long() => let
      val () = println! ("supersede: ", which, ": gh run list wrote more than 524288 bytes: nothing is cancelled")
    in println! ("next step: run gh run list with the same arguments and see what it writes: 100 runs of four fields take far less") end
  | ~Listing_unexpected(first, shown) => let
      val () = println! ("supersede: ", which, ": gh run list wrote what its --json listing of runs rules out: nothing is cancelled")
      val () = print! ("its first bytes (at most 200): ")
      val () = print_text(first, 0, shown)
      val () = println! ()
      val () = $A.free<byte>(first)
    in println! ("next step: compare that with gh's --json databaseId,headBranch,headSha,status (a list of objects with those four fields, the id a number) and change supersede for the gh that wrote it") end

(* Both listings read, then the rule: the exit status *)
fn _with_queue_ref {l:agz}{repository_start,repository_stop,workflow_start,workflow_stop,sha_start,sha_stop:nat |
    repository_start <= repository_stop; workflow_start <= workflow_stop; sha_start <= sha_stop;
    repository_stop <= 4096; workflow_stop <= 4096; sha_stop <= 4096}
  (pull_request: int, args: !arguments_of(l), repository_start: int repository_start, repository_stop: int repository_stop,
   workflow_start: int workflow_start, workflow_stop: int workflow_stop, sha_start: int sha_start, sha_stop: int sha_stop): int =
  case+ _listing(args, repository_start, repository_stop, workflow_start, workflow_stop, sha_start, sha_stop, "queued") of
  | ~Listing_unreadable(reason) => let
      val () = _say_unreadable("the queued runs", reason)
    in 1 end
  | ~Listing_read(queued) =>
    (case+ _listing(args, repository_start, repository_stop, workflow_start, workflow_stop, sha_start, sha_stop, "in_progress") of
     | ~Listing_unreadable(reason) => let
         val () = _free_runs(queued)
         val () = _say_unreadable("the runs in progress", reason)
       in 1 end
     | ~Listing_read(in_progress) => let
         val () = _act(_append(queued, in_progress), pull_request, args, repository_start, repository_stop,
                       workflow_start, workflow_stop, sha_start, sha_stop)
       in 0 end)

fn _usage (): int = let
  val () = println! ("usage: supersede REPOSITORY WORKFLOW QUEUE_REF GROUP_SHA")
in 2 end

(* The four arguments found, the queue ref parsed: the exit status *)
fn _with_arguments {l:agz}{count:nat | count <= 4096} (args: !arguments_of(l), count: int count): int = let
  val program_end = byte_from(args, count, 0, 0)
in
  if program_end >= count then _usage()
  else let
    val repository_end = byte_from(args, count, program_end + 1, 0)
  in
    if repository_end >= count then _usage()
    else let
      val workflow_end = byte_from(args, count, repository_end + 1, 0)
    in
      if workflow_end >= count then _usage()
      else let
        val ref_end = byte_from(args, count, workflow_end + 1, 0)
      in
        if ref_end >= count then _usage()
        else let
          val sha_end = byte_from(args, count, ref_end + 1, 0)
        in
          if sha_end + 1 <> count then _usage()
          else
            (case+ parse_queue_ref(args, workflow_end + 1, ref_end) of
             | ~Queue_ref(pull_request) =>
               _with_queue_ref(pull_request, args, program_end + 1, repository_end, repository_end + 1, workflow_end, ref_end + 1, sha_end)
             | ~Not_a_queue_ref() => let
                 val () = print! ("supersede: ")
                 val () = print_text(args, workflow_end + 1, ref_end)
                 val () = println! (" is not a merge-queue ref (refs/heads/gh-readonly-queue/<base>/pr-<number>-<40 hex>, or the branch alone): nothing is cancelled")
                 val () = println! ("next step: pass the merge_group event's head_ref (github.event.merge_group.head_ref) as QUEUE_REF")
               in 1 end)
        end
      end
    end
  end
end

(* The program: its exit status *)
#pub fn supersede_run (): int

implement supersede_run () = let
  val args = $A.alloc<byte>(4096)
  val count = $R.option_unwrap_or<[k:nat | k <= 4096] int k>($E.args_read(args, 4096), 0)
  val status = _with_arguments(args, count)
  val () = $A.free<byte>(args)
in status end
