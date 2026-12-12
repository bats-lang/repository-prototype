(* recheck_list -- the pull requests of canonical-files-recheck's matrix
   (bats-lang/repository-prototype#1058, from #853). Keyword: recheck list. It replaces the jq
   filter tools/recheck-list/pulls.jq and its shell test.

   recheck_list REPOSITORY lists the open pull requests of REPOSITORY (owner/name) with gh: one
   call of the search API for each page (gh api -X GET search/issues, q=repo:REPOSITORY is:pr
   is:open archived:false, sorted by creation, oldest first, 20 a page), and writes to standard
   output the line pulls=<a JSON list of {"repository","name","number"}>, in the order the search
   gave them, for GITHUB_OUTPUT. The list is complete or nothing is written: each of these is
   refused with its own line on standard error and exit status 1: a page that answered
   incomplete_results true; pages that disagree on total_count (a pull request opened or closed
   while they were read); a count listed that is not total_count; more than 256 pull requests (a
   matrix holds at most 256 entries); gh that did not exit 0; a page longer than the bound below;
   and a page that is not the search's answer (page_of_text says what it takes).

   The bound (keyword: recheck list bound): a page is read into one array of at most 1048576
   bytes, the most the array package allocates, and a page longer than that is refused, never
   cut. 20 pull requests a page keep a page under it while their search items average under 52 KB
   (quire's open pull requests averaged 17 KB on 2026-12-10, their bodies included). At most 13
   pages are read (256 / 20, rounded up), under the search API's 30 calls a minute. What is
   written grows with the pages read, in a sized rope, and is printed once all are read.

   Exit status: 0 when listed; 1 when refused; 2 for arguments it does not take. *)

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

(* Why the list is refused: gh did not exit 0 for a page (its number); a page was longer than
   1048576 bytes (its number); a page is not the search's answer (its number); a page answered
   incomplete_results true; two pages disagree on total_count (the lower, the higher); the pages
   list another number of pull requests than total_count (listed, counted); total_count is over
   256 (it) *)
#pub datavtype refusal =
  | Gh_failed of (int)
  | Page_too_long of (int)
  | Page_unexpected of (int)
  | Search_incomplete of ()
  | Totals_disagree of (int, int)
  | Count_differs of (int, int)
  | Too_many of (int)

(* A page read: its total_count and how many pull requests it listed, or why the list is refused *)
#pub datavtype page_read =
  | Page_read of (int, int)
  | Page_refused of (refusal)

(* Every page read and the list complete, or why not *)
#pub datavtype listing =
  | Listed of ()
  | Refused of (refusal)

(* ============================================================
   Bytes
   ============================================================ *)

fun _matches_from {l:agz}{c:pos}{stop:nat | stop <= c}{literal_len:nat}{at:nat | at + literal_len <= stop}{m:nat | m <= literal_len} .<literal_len - m>.
  (text: !$A.arr(byte, l, c), stop: int stop, at: int at, literal: string literal_len, literal_len: int literal_len, m: int m): bool =
  if m >= literal_len then true
  else if byte2int0($A.get<byte>(text, at + m)) = char2int0(string_get_at(literal, m)) then _matches_from(text, stop, at, literal, literal_len, m + 1)
  else false

(* The place after the literal when text[0, stop) has it at at, else -1 *)
#pub fn literal_end {l:agz}{c:pos}{stop:nat | stop <= c}{at:nat | at <= stop}{literal_len:nat}
  (text: !$A.arr(byte, l, c), stop: int stop, at: int at, literal: string literal_len): [r:int | r <= stop] int r

implement literal_end (text, stop, at, literal) = let
  val literal_len = g1u2i(string1_length(literal))
in
  if at + literal_len <= stop then
    (if _matches_from(text, stop, at, literal, literal_len, 0) then at + literal_len else ~1)
  else ~1
end

(* Whether text[0, len) is the literal *)
fn _is {l:agz}{c:pos}{len:nat | len <= c}{literal_len:nat}
  (text: !$A.arr(byte, l, c), len: int len, literal: string literal_len): bool =
  literal_end(text, len, 0, literal) = len

fun _zero_run {l:agz}{c:pos}{stop:nat | stop <= c}{i:nat | i <= stop} .<stop - i>.
  (text: !$A.arr(byte, l, c), stop: int stop, i: int i): [j:nat | i <= j; j <= stop] int j =
  if i >= stop then stop
  else if byte2int0($A.get<byte>(text, i)) = 0 then i
  else _zero_run(text, stop, i + 1)

(* The first place at or after i of text[0, stop) whose byte is zero, else stop *)
#pub fn zero_from {l:agz}{c:pos}{stop:nat | stop <= c}{i:nat | i <= stop}
  (text: !$A.arr(byte, l, c), stop: int stop, i: int i): [j:nat | i <= j; j <= stop] int j

implement zero_from (text, stop, i) = _zero_run(text, stop, i)

(* from[0, n) copied to to[at, at + n) *)
fun _copy {l,to_l:agz}{c,to_c:pos}{n:nat | n <= c}{at:nat | at + n <= to_c}{i:nat | i <= n} .<n - i>.
  (from: !$A.arr(byte, l, c), n: int n, to: !$A.arr(byte, to_l, to_c), at: int at, i: int i): void =
  if i >= n then ()
  else let
    val () = $A.set<byte>(to, at + i, $A.get<byte>(from, i))
  in _copy(from, n, to, at, i + 1) end

(* text[i, stop) appended to out *)
fun _put_cells {l:agz}{c:pos}{stop:nat | stop <= c}{i:nat | i <= stop}{m:nat | m + (stop - i) <= 524288} .<stop - i>.
  (text: !$A.arr(byte, l, c), i: int i, stop: int stop, out: !$B.builder(m) >> $B.builder(m + (stop - i))): void =
  if i >= stop then ()
  else let
    val () = $B.put_char(out, $AR.low_byte(byte2int0($A.get<byte>(text, i))))
  in _put_cells(text, i + 1, stop, out) end

fun _print_cells {l:agz}{c:pos}{stop:nat | stop <= c}{i:nat | i <= stop} .<stop - i>.
  (text: !$A.arr(byte, l, c), i: int i, stop: int stop, to_error: bool): void =
  if i >= stop then ()
  else let
    val character = int2char0(byte2int0($A.get<byte>(text, i)))
    val () = if to_error then prerr_char(character) else print_char(character)
  in _print_cells(text, i + 1, stop, to_error) end

fun _print_each {count:nat} .<count>. (chunks: $B.rope_sized_list(count), to_error: bool): void =
  case+ chunks of
  | ~$B.rope_sized_nil() => ()
  | ~$B.rope_sized_cons(chunk, used, rest) => let
      val () = _print_cells(chunk, 0, used, to_error)
      val () = $A.free<byte>(chunk)
    in _print_each(rest, to_error) end

(* The chunks to standard output, or to standard error when to_error *)
#pub fn print_chunks {count:nat} (chunks: $B.rope_sized_list(count), to_error: bool): void

implement print_chunks (chunks, to_error) = _print_each(chunks, to_error)

(* An argument of a text of the program *)
#pub fn arg_text {text_len:nat | text_len <= 4096} (text: string text_len): $P.arg_entry

implement arg_text (text) = let
  var out : $B.builder(0) = $B.create()
  val () = $B.bput(out, text)
  val @(cells, length) = $B.into_arr(out)
in @(cells, length) end

(* ============================================================
   A page of the search
   ============================================================ *)

(* What a value is, for the fields read: a number that is an integer from 0 to 2147483647 is its
   value; false is -2, true -3; anything else -1 *)
fn _code {size:nat} (value: !$J.json(size)): int =
  case+ value of
  | $J.json_num(_, _, integer) =>
    (case+ integer of
     | $R.some(number) => if number >= 0 then number else ~1
     | $R.none() => ~1)
  | $J.json_bool(truth) => if truth then ~3 else ~2
  | $J.json_null() => ~1
  | $J.json_str(_, _) => ~1
  | $J.json_arr(_) => ~1
  | $J.json_obj(_) => ~1

(* The code (_code) of the first field key of an object, or -4 when it has none *)
fun _field_code {size:nat}{key_len:nat} .<size>. (fields: !$J.json_entries(size), key: string key_len): int =
  case+ fields of
  | $J.json_entries_nil() => ~4
  | $J.json_entries_cons(field_key, field_key_len, value, rest) =>
    if _is(field_key, field_key_len, key) then _code(value) else _field_code(rest, key)

(* Whether the byte is one a repository's owner and name are made of, or the slash between *)
fn _plain (byte_value: int): bool =
  (byte_value >= 48 && byte_value <= 57) || (byte_value >= 65 && byte_value <= 90) || (byte_value >= 97 && byte_value <= 122)
  || byte_value = 45 || byte_value = 46 || byte_value = 95 || byte_value = 47

(* text[i, stop) appended to out when each byte is plain: whether it was; it stops at the first
   that is not *)
fun _put_plain {l:agz}{c:pos}{stop:nat | stop <= c}{i:nat | i <= stop} .<stop - i>.
  (out: !$B.sized_rope, text: !$A.arr(byte, l, c), stop: int stop, i: int i): bool =
  if i >= stop then true
  else let
    val byte_value = byte2int0($A.get<byte>(text, i))
  in
    if _plain(byte_value) then let
      val () = $B.sized_rope_put(out, $AR.low_byte(byte_value))
    in _put_plain(out, text, stop, i + 1) end
    else false
  end

(* The place after the last "/repos/" of text[0, stop) that starts at or before at, else -1 *)
fun _after_last_repos {l:agz}{c:pos}{stop:nat | stop <= c}{at:int | at >= ~1; at + 7 <= stop} .<at + 1>.
  (text: !$A.arr(byte, l, c), stop: int stop, at: int at): [r:int | r <= stop] int r =
  if at < 0 then ~1
  else if literal_end(text, stop, at, "/repos/") >= 0 then at + 7
  else _after_last_repos(text, stop, at - 1)

(* The place after the last slash of text[floor, j), else floor *)
fun _name_start {l:agz}{c:pos}{stop:nat | stop <= c}{floor:nat}{j:nat | floor <= j; j <= stop} .<j - floor>.
  (text: !$A.arr(byte, l, c), stop: int stop, floor: int floor, j: int j): [r:nat | floor <= r; r <= j] int r =
  if j <= floor then floor
  else if byte2int0($A.get<byte>(text, j - 1)) = 47 then j
  else _name_start(text, stop, floor, j - 1)

(* The repository of a repository_url text[0, len), what follows its last "/repos/", appended to
   out, then the name field and the name, what follows the repository's last slash: whether both
   are there and plain *)
fn _put_repository {l:agz}{c:pos}{len:nat | len <= c}
  (text: !$A.arr(byte, l, c), len: int len, out: !$B.sized_rope): bool = let
  val start = (if len >= 7 then _after_last_repos(text, len, len - 7) else ~1): [r:int | r <= len] int r
in
  if start < 0 then false
  else let
    val name = _name_start(text, len, start, len)
  in
    if name >= len then false
    else if _put_plain(out, text, len, start) then let
      val () = $B.sized_rope_bput(out, "\",\"name\":\"")
    in _put_plain(out, text, len, name) end
    else false
  end
end

(* The repository_url of an item, appended to out as _put_repository does: whether it was *)
fn _repository_of {size:nat} (value: !$J.json(size), out: !$B.sized_rope): bool =
  case+ value of
  | $J.json_str(text, text_len) => _put_repository(text, text_len, out)
  | $J.json_null() => false
  | $J.json_bool(_) => false
  | $J.json_num(_, _, _) => false
  | $J.json_arr(_) => false
  | $J.json_obj(_) => false

(* The first field repository_url of an item, appended to out: whether it is there and was *)
fun _repository {size:nat} .<size>. (fields: !$J.json_entries(size), out: !$B.sized_rope): bool =
  case+ fields of
  | $J.json_entries_nil() => false
  | $J.json_entries_cons(key, key_len, value, rest) =>
    if _is(key, key_len, "repository_url") then _repository_of(value, out) else _repository(rest, out)

(* The digits of number from the place (a power of ten, places of them) down, the zeros before
   the first other digit left out *)
fun _put_digits {places:nat} .<places>. (out: !$B.sized_rope, number: int, place: int, places: int places, started: bool): void =
  if places <= 0 then ()
  else let
    val digit = (number / place) % 10
    val now = started || digit > 0 || places = 1
  in
    if now then let
      val () = $B.sized_rope_put(out, $AR.low_byte(48 + digit))
    in _put_digits(out, number, place / 10, places - 1, true) end
    else _put_digits(out, number, place / 10, places - 1, false)
  end

(* An item of the page whose fields are given, appended to out as {"repository":"<owner>/<name>",
   "name":"<name>","number":<number>}, after a comma when comma: whether it has a number and a
   repository_url *)
fn _pull_of_fields {size:nat} (fields: !$J.json_entries(size), out: !$B.sized_rope, comma: bool): bool = let
  val number = _field_code(fields, "number")
in
  if number < 0 then false
  else let
    val () = if comma then $B.sized_rope_put(out, 44)
    val () = $B.sized_rope_bput(out, "{\"repository\":\"")
    val named = _repository(fields, out)
    val () = $B.sized_rope_bput(out, "\",\"number\":")
    val () = _put_digits(out, number, 1000000000, 10, false)
    val () = $B.sized_rope_put(out, 125)
  in named end
end

(* An item appended to out as _pull_of_fields does: whether it is an object that was *)
fn _pull {size:nat} (item: !$J.json(size), out: !$B.sized_rope, comma: bool): bool =
  case+ item of
  | $J.json_obj(fields) => _pull_of_fields(fields, out, comma)
  | $J.json_null() => false
  | $J.json_bool(_) => false
  | $J.json_num(_, _, _) => false
  | $J.json_str(_, _) => false
  | $J.json_arr(_) => false

(* The items appended to out, after count of them and after a comma when listed: how many in
   all, or -1 when one is not a pull request *)
fun _pulls {size:nat} .<size>. (items: !$J.json_list(size), out: !$B.sized_rope, listed: bool, count: int): int =
  case+ items of
  | $J.json_list_nil() => count
  | $J.json_list_cons(item, rest) =>
    if _pull(item, out, listed || count > 0) then _pulls(rest, out, listed, count + 1) else ~1

(* The items of a page appended to out: how many, or -1 when they are not a list of pull requests *)
fn _list_of {size:nat} (value: !$J.json(size), out: !$B.sized_rope, listed: bool): int =
  case+ value of
  | $J.json_arr(items) => _pulls(items, out, listed, 0)
  | $J.json_null() => ~1
  | $J.json_bool(_) => ~1
  | $J.json_num(_, _, _) => ~1
  | $J.json_str(_, _) => ~1
  | $J.json_obj(_) => ~1

(* The first field items of a page appended to out: how many, or -1 when it has none or they
   are not pull requests *)
fun _items {size:nat} .<size>. (fields: !$J.json_entries(size), listed: bool, out: !$B.sized_rope): int =
  case+ fields of
  | $J.json_entries_nil() => ~1
  | $J.json_entries_cons(key, key_len, value, rest) =>
    if _is(key, key_len, "items") then _list_of(value, out, listed) else _items(rest, listed, out)

(* The page whose fields are given, its pull requests appended to out *)
fn _page_of_fields {size:nat} (fields: !$J.json_entries(size), page: int, listed: bool, out: !$B.sized_rope): page_read = let
  val total = _field_code(fields, "total_count")
  val incomplete = _field_code(fields, "incomplete_results")
in
  if total < 0 then Page_refused(Page_unexpected(page))
  else if incomplete = ~3 then Page_refused(Search_incomplete())
  else if incomplete <> ~2 then Page_refused(Page_unexpected(page))
  else let
    val count = _items(fields, listed, out)
  in
    if count < 0 then Page_refused(Page_unexpected(page)) else Page_read(total, count)
  end
end

(* The page whose value is root, its pull requests appended to out *)
fn _page_of_root {size:nat} (root: !$J.json(size), page: int, listed: bool, out: !$B.sized_rope): page_read =
  case+ root of
  | $J.json_obj(fields) => _page_of_fields(fields, page, listed, out)
  | $J.json_null() => Page_refused(Page_unexpected(page))
  | $J.json_bool(_) => Page_refused(Page_unexpected(page))
  | $J.json_num(_, _, _) => Page_refused(Page_unexpected(page))
  | $J.json_str(_, _) => Page_refused(Page_unexpected(page))
  | $J.json_arr(_) => Page_refused(Page_unexpected(page))

(* text[0, len), the page page of the search as gh api wrote it, read: its pull requests are
   appended to out (after a comma when listed, some are there already) and its total_count and
   their count are answered. The page is the search's answer when it is a JSON object with a
   number total_count (an integer from 0), a boolean incomplete_results and a list items, each an
   object with a number number (an integer from 0) and a string repository_url whose repository,
   what follows its last "/repos/", is of letters, digits, '-', '.', '_' and '/' and has a name
   after its last slash. Other fields are left alone. A page that answered incomplete_results
   true is Search_incomplete; any other that is not the answer is Page_unexpected. *)
#pub fn page_of_text {l:agz}{c:pos}{len:nat | len <= c; len <= 1048576}
  (text: !$A.arr(byte, l, c), len: int len, page: int, listed: bool, out: !$B.sized_rope): page_read

implement page_of_text (text, len, page, listed, out) =
  if len <= 0 then Page_refused(Page_unexpected(page))
  else let
    val exact = $A.alloc<byte>(len)
    val () = _copy(text, len, exact, 0, 0)
    val @(frozen, view) = $A.freeze<byte>(exact)
    val read =
      (case+ $J.parse_text(view, len) of
       | ~$R.ok(root) => let
           val answer = _page_of_root(root, page, listed, out)
           val () = $J.json_free(root)
         in answer end
       | ~$R.err(failure) => let
           val _ = $J.parse_error_pos(failure)
         in Page_refused(Page_unexpected(page)) end): page_read
    val () = $A.drop<byte>(frozen, view)
    val () = $A.free<byte>($A.thaw<byte>(frozen))
  in read end

(* ============================================================
   Running gh, page after page
   ============================================================ *)

(* The arguments of recheck_list: argv[0] and the repository, each followed by a zero byte *)
vtypedef arguments_of (l:addr) = $A.arr(byte, l, 4096)

(* The query of the search of the repository args[start, stop) *)
fn _query {l:agz}{start,stop:nat | start <= stop; stop <= 4096}
  (args: !arguments_of(l), start: int start, stop: int stop): $P.arg_entry = let
  var out : $B.builder(0) = $B.create()
  val () = $B.bput(out, "q=repo:")
  val () = _put_cells(args, start, stop, out)
  val () = $B.bput(out, " is:pr is:open archived:false")
  val @(cells, length) = $B.into_arr(out)
in @(cells, length) end

(* The argument of the page *)
fn _page_argument (page: int): $P.arg_entry = let
  var out : $B.builder(0) = $B.create()
  val () = $B.bput(out, "page=")
  val () = $B.put_int(out, page)
  val @(cells, length) = $B.into_arr(out)
in @(cells, length) end

(* The chunks copied into the page from at: how many bytes it then holds, or -1 when they do not
   fit *)
fun _gather {count:nat}{l:agz}{at:nat | at <= 1048576} .<count>.
  (chunks: $B.rope_sized_list(count), text: !$A.arr(byte, l, 1048576), at: int at): [r:int | r <= 1048576] int r =
  case+ chunks of
  | ~$B.rope_sized_nil() => at
  | ~$B.rope_sized_cons(chunk, used, rest) =>
    if at + used > 1048576 then let
      val () = $A.free<byte>(chunk)
      val () = $B.rope_sized_list_free(rest)
    in ~1 end
    else let
      val () = _copy(chunk, used, text, at, 0)
      val () = $A.free<byte>(chunk)
    in _gather(rest, text, at + used) end

(* What gh wrote for the page, read as page_of_text reads it *)
fn _page_of_output (output: $B.sized_rope, page: int, listed: bool, out: !$B.sized_rope): page_read = let
  val text = $A.alloc<byte>(1048576)
  val len = _gather($B.sized_rope_chunks(output), text, 0)
in
  if len < 0 then let
    val () = $A.free<byte>(text)
  in Page_refused(Page_too_long(page)) end
  else let
    val read = page_of_text(text, len, page, listed, out)
    val () = $A.free<byte>(text)
  in read end
end

(* The page of the search of the repository args[start, stop), its pull requests appended to out;
   when gh does not exit 0, process's message for it is printed to standard error *)
fn _read_page {l:agz}{start,stop:nat | start <= stop; stop <= 4096}
  (args: !arguments_of(l), start: int start, stop: int stop, page: int, listed: bool, out: !$B.sized_rope): page_read = let
  val arguments =
    $L.list_vt_cons(arg_text("api"), $L.list_vt_cons(arg_text("-X"), $L.list_vt_cons(arg_text("GET"),
    $L.list_vt_cons(arg_text("search/issues"), $L.list_vt_cons(arg_text("-f"), $L.list_vt_cons(_query(args, start, stop),
    $L.list_vt_cons(arg_text("-f"), $L.list_vt_cons(arg_text("sort=created"), $L.list_vt_cons(arg_text("-f"), $L.list_vt_cons(arg_text("order=asc"),
    $L.list_vt_cons(arg_text("-F"), $L.list_vt_cons(arg_text("per_page=20"), $L.list_vt_cons(arg_text("-F"), $L.list_vt_cons(_page_argument(page),
    $L.list_vt_nil()))))))))))))))
in
  case+ $P.run_or_fail("gh", arguments) of
  | ~$R.ok(output) => _page_of_output(output, page, listed, out)
  | ~$R.err(failure) => let
      val () = print_chunks($B.sized_rope_chunks($P.run_failure_message(failure)), true)
    in Page_refused(Gh_failed(page)) end
end

(* The pages from page to last, each with total_count total, after listed pull requests *)
fun _pages {l:agz}{start,stop:nat | start <= stop; stop <= 4096}{page:pos}{last:pos | page <= last + 1} .<last + 1 - page>.
  (args: !arguments_of(l), start: int start, stop: int stop, page: int page, last: int last, total: int, listed: int,
   out: !$B.sized_rope): listing =
  if page > last then
    (if listed = total then Listed() else Refused(Count_differs(listed, total)))
  else
    (case+ _read_page(args, start, stop, page, listed > 0, out) of
     | ~Page_refused(why) => Refused(why)
     | ~Page_read(page_total, count) =>
       if page_total < total then Refused(Totals_disagree(page_total, total))
       else if page_total > total then Refused(Totals_disagree(total, page_total))
       else _pages(args, start, stop, page + 1, last, total, listed + count, out))

(* Every page of the search of the repository args[start, stop), their pull requests appended to
   out: the first page's total_count says how many pages there are *)
fn _list {l:agz}{start,stop:nat | start <= stop; stop <= 4096}
  (args: !arguments_of(l), start: int start, stop: int stop, out: !$B.sized_rope): listing =
  case+ _read_page(args, start, stop, 1, false, out) of
  | ~Page_refused(why) => Refused(why)
  | ~Page_read(total, count) =>
    if total > 256 then Refused(Too_many(total))
    else let
      val pages = g1ofg0((total + 19) / 20)
      val last = (if pages >= 1 then pages else 1): [n:pos] int n
    in _pages(args, start, stop, 2, last, total, count, out) end

(* Why the list is refused, a line on standard error *)
fn _say (why: refusal): void =
  case+ why of
  | ~Gh_failed(page) =>
    prerrln! ("recheck_list: gh could not read page ", page, " of the search, as its message above says: nothing is listed")
  | ~Page_too_long(page) =>
    prerrln! ("recheck_list: page ", page, " of the search is longer than 1048576 bytes, the most a page is read into: nothing is listed")
  | ~Page_unexpected(page) =>
    prerrln! ("recheck_list: page ", page, " of the search is not its answer (an object with a number total_count, a boolean incomplete_results and a list items, each an object with a number number and a string repository_url of /repos/<owner>/<name>): nothing is listed")
  | ~Search_incomplete() =>
    prerrln! ("recheck_list: the search answered incomplete_results true: run again")
  | ~Totals_disagree(lower, higher) =>
    prerrln! ("recheck_list: the pages of the search disagree on total_count (", lower, ", ", higher, "): run again")
  | ~Count_differs(listed, total) =>
    prerrln! ("recheck_list: the pages list ", listed, " pull requests and the search counts ", total, ": run again")
  | ~Too_many(total) =>
    prerrln! ("recheck_list: ", total, " open pull requests, and a matrix has at most 256 entries")

(* The list of the repository args[start, stop) written, or why not said: the exit status *)
fn _listed {l:agz}{start,stop:nat | start <= stop; stop <= 4096}
  (args: !arguments_of(l), start: int start, stop: int stop): int = let
  val out = $B.sized_rope_create()
in
  case+ _list(args, start, stop, out) of
  | ~Listed() => let
      val () = print! ("pulls=[")
      val () = print_chunks($B.sized_rope_chunks(out), false)
      val () = println! ("]")
    in 0 end
  | ~Refused(why) => let
      val () = $B.rope_sized_list_free($B.sized_rope_chunks(out))
      val () = _say(why)
    in 1 end
end

(* The one argument found: the exit status *)
fn _with_arguments {l:agz}{count:nat | count <= 4096} (args: !arguments_of(l), count: int count): int = let
  val program_end = zero_from(args, count, 0)
in
  if program_end >= count then 2
  else let
    val repository_end = zero_from(args, count, program_end + 1)
  in
    if repository_end + 1 = count && repository_end > program_end + 1 then _listed(args, program_end + 1, repository_end)
    else 2
  end
end

(* The program: its exit status *)
#pub fn recheck_list_run (): int

implement recheck_list_run () = let
  val args = $A.alloc<byte>(4096)
  val count = $R.option_unwrap_or<[k:nat | k <= 4096] int k>($E.args_read(args, 4096), 0)
  val status = _with_arguments(args, count)
  val () = $A.free<byte>(args)
  val () = if status = 2 then prerrln! ("usage: recheck_list REPOSITORY")
in status end
