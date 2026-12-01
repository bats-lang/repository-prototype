(* supersede -- cancels the merge-queue runs a newly requested group supersedes
   (bats-lang/repository-prototype#522, the decision is bats-lang/quire#729). Keyword: supersede.

   supersede REPOSITORY WORKFLOW HEAD_REF HEAD_SHA

   REPOSITORY is OWNER/NAME, WORKFLOW the file name of the workflow whose runs are
   judged (check.yml), HEAD_REF and HEAD_SHA the `head_ref` and `head_sha` of the
   `merge_group` event (gh-readonly-queue/main/pr-N-<sha> and its commit). It
   is quire's supersede.yml (25 lines of shell, gh and jq) as a typed program, with
   its rule unchanged. A run is cancelled only when all hold:

   - it is a run of the workflow with the event merge_group, still queued or in
     progress (the two live lists `gh run list` is asked for, in that order);
   - its head branch is a queue ref gh-readonly-queue/<base>/pr-<N>-<sha> of the
     requested group's pull request N (the base may hold slashes; N is one to nine
     digits, the sha at least one lowercase hexadecimal digit);
   - its head sha is another commit than the requested group's (the same commit is
     the same tree, kept);
   - its run id is lower than the id of the requested group's own run (the
     highest id of the runs with the group's sha); a newer run is kept.

   If no run has the group's sha nothing is cancelled. A cancel that fails (the run
   finished) is said and is not an error. The outcomes are said in the lines the shell
   printed. The status is 1 when gh fails to list, its answer is not a list of runs
   with the four fields, or the requested ref is not a queue ref (nothing is cancelled),
   2 for arguments it does not take. gh is the only dependency (no jq); the answer is
   parsed with the json package into datatypes matched with case+: run_status,
   queue_ref, and the decision (the pure function `_decide`, from the parsed runs to
   the ids to cancel).

   A run id is a lint (ids are over 2^31), compared as a number and handed to gh
   as its own digits. Bounds: a branch or a sha of a run at most 4096 bytes (a longer
   one is a failure), an id at most 18 digits, a gh answer at most 524288 bytes (a
   longer one is a failure, never a cut list), an argument at most 255 bytes. *)

#include "share/atspre_staload.hats"

#use array as A
#use arith as AR
#use builder as B
#use env as E
#use json as J
#use list as L
#use process as P
#use result as R

staload "support.sats"

#pub fun supersede_run (): int

(* ============================================================
   Typed values
   ============================================================ *)

datatype run_status =
  | Run_queued
  | Run_in_progress
  | Run_other_status

(* What a head branch is: a queue ref of a pull request (its number is returned beside), a queue ref
   whose number does not fit nine digits, or no queue ref at all *)
datatype queue_ref =
  | Queue_ref
  | Queue_ref_number_too_large
  | Not_a_queue_ref

(* A parsed run: its id, status, branch kind and pull request number, and whether its head sha is the requested group's *)
datavtype run_list(int) =
  | run_nil(0) of ()
  | {n:nat} run_cons(n + 1) of (lint, run_status, queue_ref, int, bool, run_list(n))

vtypedef run_list_v = [n:nat] run_list(n)

datavtype id_list(int) =
  | id_nil(0) of ()
  | {n:nat} id_cons(n + 1) of (lint, id_list(n))

(* What the runs say to do *)
datavtype decision =
  | Decision_no_group_run of ()
  | Decision_none_superseded of (lint)
  | {n:nat} Decision_cancel of (lint, id_list(n))

fun _free_runs {n:nat} .<n>. (runs: run_list(n)): void =
  case+ runs of
  | ~run_nil() => ()
  | ~run_cons(_, _, _, _, _, rest) => _free_runs(rest)

fun _free_ids {n:nat} .<n>. (ids: id_list(n)): void =
  case+ ids of
  | ~id_nil() => ()
  | ~id_cons(_, rest) => _free_ids(rest)

fun _append {a,b:nat} .<a>. (first: run_list(a), second: run_list(b)): run_list(a + b) =
  case+ first of
  | ~run_nil() => second
  | ~run_cons(id, status, kind, number, same, rest) => run_cons(id, status, kind, number, same, _append(rest, second))

(* ============================================================
   The queue ref of a branch
   ============================================================ *)

(* The place after the last '/' of b[i, k), or i when there is none *)
fun _after_last_slash {l:agz}{n:pos}{k:nat | k <= n}{i:nat | i <= k} .<k - i>.
  (b: !$A.borrow(byte, l, n), k: int k, i: int i): [j:nat | i <= j; j <= k] int j = let
  val slash = find_byte(b, k, i, 47)
in
  if slash >= k then i else _after_last_slash(b, k, slash + 1)
end

(* The value of the digits b[i, k), at most nine of them (no overflow) *)
fun _digits_value {l:agz}{n:pos}{k:nat | k <= n}{i:nat | i <= k} .<k - i>.
  (b: !$A.borrow(byte, l, n), k: int k, i: int i, value: int): int =
  if i >= k then value
  else _digits_value(b, k, i + 1, value * 10 + byte2int0($A.read<byte>(b, i)) - 48)

(* The branch b[start, k) as a queue ref gh-readonly-queue/<base>/pr-<N>-<sha>: the kind and N (0 for the others).
   The base is not empty, N is digits, the sha is lowercase hexadecimal digits and not empty. *)
fn _parse_queue_ref {l:agz}{n:pos}{k:nat | k <= n}{start:nat | start <= k}
  (b: !$A.borrow(byte, l, n), k: int k, start: int start): @(queue_ref, int) = let
  val after_prefix = lit_step(b, k, start, "gh-readonly-queue/")
in
  if after_prefix < 0 then @(Not_a_queue_ref(), 0)
  else let
    val tail = _after_last_slash(b, k, after_prefix)
  in
    if tail < after_prefix + 2 then @(Not_a_queue_ref(), 0)
    else let
      val number_start = lit_step(b, k, tail, "pr-")
    in
      if number_start < 0 then @(Not_a_queue_ref(), 0)
      else let
        val number_stop = class_end(b, k, number_start, Class_digit())
      in
        if number_stop <= number_start then @(Not_a_queue_ref(), 0)
        else if number_stop >= k then @(Not_a_queue_ref(), 0)
        else if byte2int0($A.read<byte>(b, number_stop)) != 45 then @(Not_a_queue_ref(), 0)
        else if number_stop + 1 >= k then @(Not_a_queue_ref(), 0)
        else if hex_step(b, k, number_stop + 1, k - (number_stop + 1)) < 0 then @(Not_a_queue_ref(), 0)
        else if number_stop - number_start > 9 then @(Queue_ref_number_too_large(), 0)
        else @(Queue_ref(), _digits_value(b, number_stop, number_start, 0))
      end
    end
  end
end

fn _status_of {l:agz}{len:nat | len <= 524288}
  (b: !$A.borrow(byte, l, 524288), len: int len): run_status =
  if line_is(b, 0, len, "queued") then Run_queued()
  else if line_is(b, 0, len, "in_progress") then Run_in_progress()
  else Run_other_status()

(* ============================================================
   The decision: a pure function of the parsed runs
   ============================================================ *)

(* The run of the requested group: the highest id among the runs with its sha *)
fun _trigger {n:nat} .<n>. (runs: !run_list(n), found: bool, best: lint): @(bool, lint) =
  case+ runs of
  | run_nil() => @(found, best)
  | run_cons(id, _, _, _, same, rest) =>
    if same && ((~found) || id > best) then _trigger(rest, true, id) else _trigger(rest, found, best)

fn _is_live (status: run_status): bool =
  case+ status of
  | Run_queued() => true
  | Run_in_progress() => true
  | Run_other_status() => false

fn _is_pull_request (kind: queue_ref, number: int, pr: int): bool =
  case+ kind of
  | Queue_ref() => number = pr
  | Queue_ref_number_too_large() => false
  | Not_a_queue_ref() => false

(* The ids to cancel, in the order of the runs: live, of the pull request, of another commit, older than the group's run *)
fun _superseded {n:nat} .<n>. (runs: !run_list(n), pr: int, trigger: lint): [m:nat] id_list(m) =
  case+ runs of
  | run_nil() => id_nil()
  | run_cons(id, status, kind, number, same, rest) => let
      val keep = _is_live(status) && _is_pull_request(kind, number, pr) && (~same) && id < trigger
      val others = _superseded(rest, pr, trigger)
    in
      if keep then id_cons(id, others) else others
    end

fn _decide {n:nat} (runs: !run_list(n), pr: int): decision = let
  val @(found, trigger) = _trigger(runs, false, 0L)
in
  if ~found then Decision_no_group_run()
  else let
    val ids = _superseded(runs, pr, trigger)
  in
    case+ ids of
    | id_nil() => let val () = _free_ids(ids) in Decision_none_superseded(trigger) end
    | id_cons _ => Decision_cancel(trigger, ids)
  end
end

(* ============================================================
   The runs of gh's answer
   ============================================================ *)

fn _text_length {literal_len:nat} (literal: string literal_len): int literal_len =
  g1u2i(string1_length(literal))

fun _text_is {l:agz}{cap:pos}{dlen:nat | dlen <= cap}{literal_len:nat | dlen == literal_len}
  {i:nat | i <= dlen} .<dlen - i>.
  (text: !$A.arr(byte, l, cap), dlen: int dlen, literal: string literal_len, i: int i): bool =
  if i >= dlen then true
  else if byte2int0($A.get<byte>(text, i)) = char2int0(string_get_at(literal, i)) then
    _text_is(text, dlen, literal, i + 1)
  else false

(* Whether the string text[0, dlen) is exactly the literal *)
fn _string_is {l:agz}{cap:pos}{dlen:nat | dlen <= cap}{literal_len:nat}
  (text: !$A.arr(byte, l, cap), dlen: int dlen, literal: string literal_len): bool =
  if dlen = _text_length(literal) then _text_is(text, dlen, literal, 0) else false

fun _copy_loop {l:agz}{cap:pos}{dlen:nat | dlen <= cap; dlen <= 4096}{i:nat | i <= dlen}
  {used:nat | used + (dlen - i) <= 524288} .<dlen - i>.
  (text: !$A.arr(byte, l, cap), dlen: int dlen, i: int i,
   out: !$B.builder(used) >> $B.builder(used + (dlen - i))): void =
  if i >= dlen then ()
  else let
    val () = $B.put_char(out, $AR.low_byte(byte2int0($A.get<byte>(text, i))))
  in _copy_loop(text, dlen, i + 1, out) end

(* The bytes of a JSON string appended to the empty builder: whether it fits (at most 4096 bytes) *)
fn _copy_string {l:agz}{cap:pos}{dlen:nat | dlen <= cap}
  (text: !$A.arr(byte, l, cap), dlen: int dlen, out: !$B.builder(0) >> $B.builder_v): bool =
  if dlen <= 4096 then let val () = _copy_loop(text, dlen, 0, out) in true end else false

(* The string value of the field key of the object, copied to the empty builder out: whether the object has
   such a field with a string that fits. The first field of the name counts. *)
fun _find_text {fields_size:nat}{key_len:nat} .<fields_size>.
  (fields: !$J.json_entries(fields_size), key: string key_len,
   out: !$B.builder(0) >> $B.builder_v): bool =
  case+ fields of
  | $J.json_entries_nil() => false
  | $J.json_entries_cons(field_key, field_key_len, value, rest) =>
    if _string_is(field_key, field_key_len, key) then
      (case+ value of
       | $J.json_str(text, text_len) => _copy_string(text, text_len, out)
       | _ => false)
    else _find_text(rest, key, out)

fun _lexeme_value {l:agz}{cap:pos}{len:nat | len <= cap}{i:nat | i <= len} .<len - i>.
  (text: !$A.arr(byte, l, cap), len: int len, i: int i, value: lint): @(bool, lint) =
  if i >= len then @(true, value)
  else let
    val digit = byte2int0($A.get<byte>(text, i))
  in
    if digit >= 48 && digit <= 57 then _lexeme_value(text, len, i + 1, value * 10L + g0int2int_int_lint(digit - 48))
    else @(false, 0L)
  end

(* The number field key of the object as the digits of its lexeme (a run id does not fit an int): whether it is
   there as one to eighteen digits, and its value *)
fun _find_id {fields_size:nat}{key_len:nat} .<fields_size>.
  (fields: !$J.json_entries(fields_size), key: string key_len): @(bool, lint) =
  case+ fields of
  | $J.json_entries_nil() => @(false, 0L)
  | $J.json_entries_cons(field_key, field_key_len, value, rest) =>
    if _string_is(field_key, field_key_len, key) then
      (case+ value of
       | $J.json_num(digits, digits_len, _) =>
         if digits_len <= 18 then _lexeme_value(digits, digits_len, 0, 0L) else @(false, 0L)
       | _ => @(false, 0L))
    else _find_id(rest, key)

(* One run object consed on rest: whether it has the four fields (databaseId, headBranch, headSha, status), and the list
   (rest as it was when it has not). The group's sha is the 40 bytes group[0, 40). *)
fn _run_of {fields_size:nat}{group_loc:agz}
  (fields: !$J.json_entries(fields_size), group: !$A.borrow(byte, group_loc, 524288), rest: run_list_v): @(bool, run_list_v) = let
  var branch_builder : $B.builder(0) = $B.create()
  val has_branch = _find_text(fields, "headBranch", branch_builder)
  val @(branch_array, branch_len) = $B.to_arr(branch_builder)
  val @(branch_frozen, branch_view) = $A.freeze<byte>(branch_array)
  var sha_builder : $B.builder(0) = $B.create()
  val has_sha = _find_text(fields, "headSha", sha_builder)
  val @(sha_array, sha_len) = $B.to_arr(sha_builder)
  val @(sha_frozen, sha_view) = $A.freeze<byte>(sha_array)
  var status_builder : $B.builder(0) = $B.create()
  val has_status = _find_text(fields, "status", status_builder)
  val @(status_array, status_len) = $B.to_arr(status_builder)
  val @(status_frozen, status_view) = $A.freeze<byte>(status_array)
  val @(has_id, id) = _find_id(fields, "databaseId")
  val whole = has_branch && has_sha && has_status && has_id: bool
  val @(kind, number) = _parse_queue_ref(branch_view, branch_len, 0)
  val same = (if sha_len = 40 then range_eq(sha_view, 0, 40, group, 0) else false): bool
  val status = _status_of(status_view, status_len)
  val () = $A.drop<byte>(status_frozen, status_view)
  val () = $A.free<byte>($A.thaw<byte>(status_frozen))
  val () = $A.drop<byte>(sha_frozen, sha_view)
  val () = $A.free<byte>($A.thaw<byte>(sha_frozen))
  val () = $A.drop<byte>(branch_frozen, branch_view)
  val () = $A.free<byte>($A.thaw<byte>(branch_frozen))
in
  if whole then @(true, run_cons(id, status, kind, number, same, rest))
  else @(false, rest)
end

(* Every run of the list, in order: whether each is an object with the four fields, and the runs *)
fun _collect {list_size:nat}{group_loc:agz} .<list_size>.
  (items: !$J.json_list(list_size), group: !$A.borrow(byte, group_loc, 524288)): @(bool, run_list_v) =
  case+ items of
  | $J.json_list_nil() => @(true, run_nil())
  | $J.json_list_cons(item, rest) => let
      val @(rest_ok, rest_runs) = _collect(rest, group)
    in
      case+ item of
      | $J.json_obj(fields) => let
          val @(run_ok, runs) = _run_of(fields, group, rest_runs)
        in @(rest_ok && run_ok, runs) end
      | _ => @(false, rest_runs)
    end

fun _copy_exact {l,other_loc:agz}{n:pos}{m:nat | m <= n}{capacity:pos | m <= capacity}{i:nat | i <= m} .<m - i>.
  (source: !$A.borrow(byte, l, n), m: int m, destination: !$A.arr(byte, other_loc, capacity), i: int i): void =
  if i >= m then ()
  else let
    val () = $A.set<byte>(destination, i, $A.read<byte>(source, i))
  in _copy_exact(source, m, destination, i + 1) end

(* The JSON text text[0, len) parsed whole (the parser wants an array of exactly the text's size, so the text is
   copied to one): the runs, or false (said on standard error) when it is not a list of run objects *)
fn _runs_of_text {l,group_loc:agz}{len:nat | len <= 524288}
  (text: !$A.borrow(byte, l, 524288), len: int len, group: !$A.borrow(byte, group_loc, 524288)): @(bool, run_list_v) =
  if len <= 0 then let
    val () = prerrln! ("supersede: gh run list answered nothing, not even a list")
  in @(false, run_nil()) end
  else let
    val exact = $A.alloc<byte>(len)
    val () = _copy_exact(text, len, exact, 0)
    val @(frozen, view) = $A.freeze<byte>(exact)
    val parsed = $J.parse_text(view, len)
    val () = $A.drop<byte>(frozen, view)
    val () = $A.free<byte>($A.thaw<byte>(frozen))
  in
    case+ parsed of
    | ~$R.err(failure) => let
        val position = $J.parse_error_pos(failure)
        val () = prerrln! ("supersede: the list of runs is not JSON, at byte ", position)
      in @(false, run_nil()) end
    | ~$R.ok(root) =>
      (case+ root of
       | ~$J.json_arr(items) => let
           val @(items_ok, runs) = _collect(items, group)
           val () = $J.json_list_free(items)
           val () = if items_ok then () else prerrln! ("supersede: a run of the list lacks databaseId, headBranch, headSha or status, or is no object")
         in @(items_ok, runs) end
       | other => let
           val () = prerrln! ("supersede: the list of runs is not an array")
           val () = $J.json_free(other)
         in @(false, run_nil()) end)
  end

(* ============================================================
   The command line
   ============================================================ *)

(* A part of the arguments: where it starts and stops, at most 255 bytes *)
typedef range (n:int) = [s,e:nat | s <= e; e <= n; e - s <= 255] @(int s, int e)

fn _arg_stop {l:agz}{n:pos | n <= 4096}{len:nat | len <= n}{at:nat | at <= len}
  (a: !$A.borrow(byte, l, n), len: int len, at: int at): [e:nat | at <= e; e <= len; e - at <= 255] int e = let
  val stop = find_byte(a, len, at, 0)
in if stop - at > 255 then at else stop end

fn _arg_next {l:agz}{n:pos | n <= 4096}{len:nat | len <= n}{at:nat | at <= len}
  (a: !$A.borrow(byte, l, n), len: int len, at: int at): [next:nat | next <= len; at >= len || at < next] int next = let
  val stop = find_byte(a, len, at, 0)
in if stop >= len then len else stop + 1 end

(* The argument that starts at at: whether it is there (not empty, not too long), its range, and where the next starts *)
fn _take {l:agz}{n:pos | n <= 4096}{len:nat | len <= n}{at:nat | at <= len}
  (a: !$A.borrow(byte, l, n), len: int len, at: int at): @(bool, range(n), [next:nat | next <= len; at >= len || at < next] int next) = let
  val stop = _arg_stop(a, len, at)
  val next = _arg_next(a, len, at)
in @(stop > at, @(at, stop), next) end

fn _after_program {l:agz}{n:pos | n <= 4096}{len:nat | len <= n}
  (a: !$A.borrow(byte, l, n), len: int len): [after:nat | after <= len] int after = let
  val stop = find_byte(a, len, 0, 0)
in if stop >= len then len else stop + 1 end

(* OWNER/NAME, each of letters, digits and . _ - *)
fn _is_repository {l:agz}{n:pos | n <= 4096} (a: !$A.borrow(byte, l, n), repository: range(n)): bool = let
  val @(rs, re) = repository
  val slash = find_byte(a, re, rs, 47)
in
  if slash <= rs then false
  else if slash + 1 >= re then false
  else class_end(a, slash, rs, Class_name()) = slash && class_end(a, re, slash + 1, Class_name()) = re
end

fn _is_name {l:agz}{n:pos | n <= 4096} (a: !$A.borrow(byte, l, n), name: range(n)): bool = let
  val @(ns, ne) = name
in class_end(a, ne, ns, Class_name()) = ne end

fn _is_printable {l:agz}{n:pos | n <= 4096} (a: !$A.borrow(byte, l, n), text: range(n)): bool = let
  val @(ts, te) = text
in class_end(a, te, ts, Class_printable()) = te end

fn _is_commit {l:agz}{n:pos | n <= 4096} (a: !$A.borrow(byte, l, n), commit: range(n)): bool = let
  val @(cs, ce) = commit
in hex_step(a, ce, cs, 40) >= 0 && ce = cs + 40 end

fn _say_usage (): void =
  println! ("usage: supersede REPOSITORY WORKFLOW HEAD_REF HEAD_SHA")

(* ============================================================
   gh
   ============================================================ *)

(* A run id as its own digits, an argument of gh: the digits are counted first (at most 19 for a lint), then
   written from the first, each as value / 10^k mod 10. *)
fun _count_digits {fuel:nat} .<fuel>. (value: lint, fuel: int fuel): [c:nat | c <= fuel] int c =
  if fuel <= 0 then 0
  else if value < 10L then 1
  else 1 + _count_digits(value / 10L, fuel - 1)

(* 10 to the count, for a count of at most 18 *)
fun _power {fuel:nat} .<fuel>. (count: int, fuel: int fuel): lint =
  if fuel <= 0 then 1L
  else if count <= 0 then 1L
  else 10L * _power(count - 1, fuel - 1)

fun _put_digits {count:nat}{used:nat | used + count <= 524288} .<count>.
  (out: !$B.builder(used) >> $B.builder(used + count), value: lint, power: lint, count: int count): void =
  if count <= 0 then ()
  else let
    val digit = g0int2int_lint_int((value / power) % 10L)
    val () = $B.put_char(out, $AR.low_byte(48 + digit))
  in _put_digits(out, value, power / 10L, count - 1) end

fn _id_arg (id: lint): $P.arg_entry = let
  val value = (if id < 0L then 0L else id): lint
  val count = _count_digits(value, 19)
  var out : $B.builder(0) = $B.create()
  val () = _put_digits(out, value, _power(count - 1, 19), count)
  val @(arr, kept) = $B.to_arr(out)
in @(arr, kept) end

(* `gh run list` of the workflow's merge_group runs in the state: whether it answered and its runs *)
fn _fetch {l,group_loc:agz}{n:pos | n <= 4096}{state_len:pos | state_len <= 100}
  (a: !$A.borrow(byte, l, n), repository: range(n), workflow: range(n), state: string state_len,
   group: !$A.borrow(byte, group_loc, 524288)): @(bool, run_list_v) = let
  val @(rs, re) = repository
  val @(ws, we) = workflow
  var out : $B.builder(0) = $B.create()
  val @(status, ended) = capture_with("gh",
    $L.list_vt_cons(arg_text("gh"), $L.list_vt_cons(arg_text("run"), $L.list_vt_cons(arg_text("list"),
    $L.list_vt_cons(arg_text("--repo"), $L.list_vt_cons(arg_range("", a, rs, re, ""),
    $L.list_vt_cons(arg_text("--workflow"), $L.list_vt_cons(arg_range("", a, ws, we, ""),
    $L.list_vt_cons(arg_text("--event"), $L.list_vt_cons(arg_text("merge_group"),
    $L.list_vt_cons(arg_text("--status"), $L.list_vt_cons(arg_text(state),
    $L.list_vt_cons(arg_text("--limit"), $L.list_vt_cons(arg_text("100"),
    $L.list_vt_cons(arg_text("--json"), $L.list_vt_cons(arg_text("databaseId,headBranch,headSha,status"),
    $L.list_vt_nil()))))))))))))))), no_arguments(), out)
  val @(text_array, text_len) = $B.to_arr(out)
  val @(text_frozen, text_view) = $A.freeze<byte>(text_array)
  val result =
    (if status != 0 then let
       val () = prerrln! ("supersede: gh run list (", state, ") failed with status ", status)
     in @(false, run_nil()) end
     else
       (case+ ended of
        | Read_whole() => _runs_of_text(text_view, text_len, group)
        | Read_too_long() => let
            val () = prerrln! ("supersede: gh run list (", state, ") answered more than 524288 bytes")
          in @(false, run_nil()) end
        | Read_failed() => let
            val () = prerrln! ("supersede: gh run list (", state, ") could not be read")
          in @(false, run_nil()) end)): @(bool, run_list_v)
  val () = $A.drop<byte>(text_frozen, text_view)
  val () = $A.free<byte>($A.thaw<byte>(text_frozen))
in result end

(* `gh run cancel`: whether it cancelled (what gh said is left out: the line of the program says it) *)
fn _cancel {l:agz}{n:pos | n <= 4096} (a: !$A.borrow(byte, l, n), repository: range(n), id: lint): bool = let
  val @(rs, re) = repository
  var out : $B.builder(0) = $B.create()
  val @(status, _) = capture_with("gh",
    $L.list_vt_cons(arg_text("gh"), $L.list_vt_cons(arg_text("run"), $L.list_vt_cons(arg_text("cancel"),
    $L.list_vt_cons(_id_arg(id), $L.list_vt_cons(arg_text("--repo"), $L.list_vt_cons(arg_range("", a, rs, re, ""),
    $L.list_vt_nil())))))), no_arguments(), out)
  val () = $B.builder_free(out)
in status = 0 end

(* ============================================================
   What it says and does
   ============================================================ *)

fun _cancel_all {l:agz}{n:pos | n <= 4096}{m:nat} .<m>.
  (a: !$A.borrow(byte, l, n), repository: range(n), pr: int, trigger: lint, ids: id_list(m)): void =
  case+ ids of
  | ~id_nil() => ()
  | ~id_cons(id, rest) => let
      val () =
        (if _cancel(a, repository, id) then
           println! ("Cancelled superseded run ", id, " of pull request #", pr, " (requested group run ", trigger, ")")
         else println! ("Could not cancel run ", id, " (already finished?)"))
    in _cancel_all(a, repository, pr, trigger, rest) end

fn _act {l:agz}{n:pos | n <= 4096}
  (a: !$A.borrow(byte, l, n), repository: range(n), workflow: range(n), sha: range(n), pr: int, outcome: decision): void =
  case+ outcome of
  | ~Decision_no_group_run() => let
      val @(ws, we) = workflow
      val @(ss, se) = sha
      val () = print! ("No ")
      val () = print_range(a, ws, we)
      val () = print! (" run for the requested group ")
      val () = print_range(a, ss, se)
      val () = println! (": nothing is cancelled")
    in () end
  | ~Decision_none_superseded(trigger) =>
    println! ("No superseded run of pull request #", pr, " (requested group run ", trigger, ")")
  | ~Decision_cancel(trigger, ids) => _cancel_all(a, repository, pr, trigger, ids)

(* The command line a, len bytes, as the program runs: its status *)
fn _run {l:agz}{n:pos | n <= 4096}{len:nat | len <= n} (a: !$A.borrow(byte, l, n), len: int len): int = let
  val first = _after_program(a, len)
  val @(repository_ok, repository, next1) = _take(a, len, first)
  val @(workflow_ok, workflow, next2) = _take(a, len, next1)
  val @(ref_ok, queue_text, next3) = _take(a, len, next2)
  val @(sha_ok, sha, next4) = _take(a, len, next3)
  val valid = repository_ok && workflow_ok && ref_ok && sha_ok && next4 >= len
    && _is_repository(a, repository) && _is_name(a, workflow) && _is_printable(a, queue_text) && _is_commit(a, sha): bool
in
  if ~valid then let
    val () = _say_usage()
  in 2 end
  else let
    val @(queue_start, queue_stop) = queue_text
    val @(kind, pr) = _parse_queue_ref(a, queue_stop, queue_start)
  in
    case+ kind of
    | Not_a_queue_ref() => let
        val () = prerrln! ("supersede: the requested group's ref is no queue ref (gh-readonly-queue/BASE/pr-N-SHA): nothing is cancelled")
      in 1 end
    | Queue_ref_number_too_large() => let
        val () = prerrln! ("supersede: the pull request number of the requested group's ref is over nine digits: nothing is cancelled")
      in 1 end
    | Queue_ref() => let
        val @(sha_start, sha_stop) = sha
        var group_builder : $B.builder(0) = $B.create()
        val () = put_range(a, sha_start, sha_stop, group_builder)
        val @(group_array, _) = $B.to_arr(group_builder)
        val @(group_frozen, group_view) = $A.freeze<byte>(group_array)
        val @(queued_ok, queued) = _fetch(a, repository, workflow, "queued", group_view)
        val status =
          (if ~queued_ok then let val () = _free_runs(queued) in 1 end
           else let
             val @(progress_ok, in_progress) = _fetch(a, repository, workflow, "in_progress", group_view)
           in
             if ~progress_ok then let
               val () = _free_runs(queued)
               val () = _free_runs(in_progress)
             in 1 end
             else let
               val runs = _append(queued, in_progress)
               val outcome = _decide(runs, pr)
               val () = _free_runs(runs)
               val () = _act(a, repository, workflow, sha, pr, outcome)
             in 0 end
           end): int
        val () = $A.drop<byte>(group_frozen, group_view)
        val () = $A.free<byte>($A.thaw<byte>(group_frozen))
      in status end
  end
end

implement supersede_run () = let
  val buffer = $A.alloc<byte>(4096)
  val [len:int] len = (case+ $E.args_read(buffer, 4096) of | ~$R.some(count) => count | ~$R.none() => 0): [count:nat | count <= 4096] int count
  val @(frozen, view) = $A.freeze<byte>(buffer)
  val status = _run(view, len)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in status end
