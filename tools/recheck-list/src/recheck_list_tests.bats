(* recheck_list_tests -- the tests of recheck_list (bats-lang/repository-prototype#1058), run by
   `bats test` in tools/recheck-list after `bats build`. Keyword: recheck list tests. They are the
   rows of the jq test they replace (#853) and the ways a page is not the search's answer.

   In this process: page_of_text on pages planted as JSON: the pull requests of a page read in
   order, and each way a page is not the search's answer refused (the page, total_count,
   incomplete_results, items, an item, its number and its repository_url, each of every other
   JSON kind or missing).

   Run as a program: each case writes the pages gh is to print (gh-search-page-N.json) under
   build/recheck-list-tests/<case>, copies the package's own gh_stand_in there as bin/gh, and runs
   the built dist/debug/recheck_list in that directory with bin first on PATH: 250 open pull
   requests on 13 pages listed in order, none, 257 (one more than a matrix holds), a page that
   answered incomplete_results, pages that disagree on total_count, a short last page, gh that
   could not read a page, a page too long, a page that is not JSON, and arguments it does not
   take. Its standard output, standard error and exit status are judged; a failing case prints
   what it saw. *)

#include "share/atspre_staload.hats"

#use array as A
#use arith as AR
#use builder as B
#use file as F
#use list as L
#use process as P
#use result as R

staload "recheck_list.sats"

(* ============================================================
   Texts
   ============================================================ *)

fun _put_from {l:agz}{c:pos}{stop:nat | stop <= c}{i:nat | i <= stop}{m:nat | m + (stop - i) <= 524288} .<stop - i>.
  (text: !$A.arr(byte, l, c), i: int i, stop: int stop, out: !$B.builder(m) >> $B.builder(m + (stop - i))): void =
  if i >= stop then ()
  else let
    val () = $B.put_char(out, $AR.low_byte(byte2int0($A.get<byte>(text, i))))
  in _put_from(text, i + 1, stop, out) end

(* The chunks appended to out, as far as 524288 bytes hold them *)
fun _chunks_into {count:nat}{m:nat | m <= 524288} .<count>.
  (chunks: $B.rope_sized_list(count), out: !$B.builder(m) >> $B.builder_v): void =
  case+ chunks of
  | ~$B.rope_sized_nil() => ()
  | ~$B.rope_sized_cons(chunk, used, rest) =>
    if $B.length(out) + used > 524288 then let
      val () = $A.free<byte>(chunk)
      val () = $B.rope_sized_list_free(rest)
    in () end
    else let
      val () = _put_from(chunk, 0, used, out)
      val () = $A.free<byte>(chunk)
    in _chunks_into(rest, out) end

(* Whether a[0, a_len) and b[0, b_len) are the same bytes *)
fun _same_from {la,lb:agz}{ca,cb:pos}{a_len:nat | a_len <= ca}{b_len:nat | b_len <= cb}{i:nat | i <= a_len} .<a_len - i>.
  (a: !$A.arr(byte, la, ca), a_len: int a_len, b: !$A.arr(byte, lb, cb), b_len: int b_len, i: int i): bool =
  if i >= a_len then a_len = b_len
  else if i >= b_len then false
  else if byte2int0($A.get<byte>(a, i)) = byte2int0($A.get<byte>(b, i)) then _same_from(a, a_len, b, b_len, i + 1)
  else false

(* The digits of a number from 0 to 2147483647 appended to the rope *)
fun _put_number {places:nat} .<places>. (out: !$B.sized_rope, number: int, place: int, places: int places, started: bool): void =
  if places <= 0 then ()
  else let
    val digit = (number / place) % 10
    val now = started || digit > 0 || places = 1
    val () = if now then $B.sized_rope_put(out, $AR.low_byte(48 + digit))
  in _put_number(out, number, place / 10, places - 1, now) end

fn _number (out: !$B.sized_rope, number: int): void = _put_number(out, number, 1000000000, 10, false)

(* ============================================================
   In this process
   ============================================================ *)

(* Which refusal: 1 Gh_failed, 2 Page_too_long, 3 Page_unexpected (of page 1), 4 Search_incomplete,
   5 Totals_disagree, 6 Count_differs, 7 Too_many; 0 Page_unexpected of another page *)
fn _which (why: refusal): int =
  case+ why of
  | ~Gh_failed(_) => 1
  | ~Page_too_long(_) => 2
  | ~Page_unexpected(page) => if page = 1 then 3 else 0
  | ~Search_incomplete() => 4
  | ~Totals_disagree(_, _) => 5
  | ~Count_differs(_, _) => 6
  | ~Too_many(_) => 7

(* page_of_text on the JSON text as page 1, nothing listed before it; out holds what it appended *)
fn _page_answer {json_len:nat | json_len <= 4096} (json: string json_len, out: !$B.sized_rope): page_read = let
  var text : $B.builder(0) = $B.create()
  val () = $B.bput(text, json)
  val @(cells, len) = $B.to_arr(text)
  val read = page_of_text(cells, len, 1, false, out)
  val () = $A.free<byte>(cells)
in read end

(* Whether the JSON text is refused as the refusal which (_which) *)
fn _refused_as {json_len:nat | json_len <= 4096} (json: string json_len, which: int): bool = let
  val out = $B.sized_rope_create()
  val read = _page_answer(json, out)
  val () = $B.rope_sized_list_free($B.sized_rope_chunks(out))
in
  case+ read of
  | ~Page_read(_, _) => let
      val () = println! ("FAIL: read as a page: ", json)
    in false end
  | ~Page_refused(why) => let
      val made = _which(why)
      val () = if made = which then () else println! ("FAIL: ", json, " refused as ", made, " (", which, " wanted)")
    in made = which end
end

fn _unexpected {json_len:nat | json_len <= 4096} (json: string json_len): bool = _refused_as(json, 3)

(* Whether the JSON text is read as a page of total_count total and count pull requests,
   appending the text pulls *)
fn _read_as {json_len,pulls_len:nat | json_len <= 4096; pulls_len <= 4096}
  (json: string json_len, total: int, count: int, pulls: string pulls_len): bool = let
  val out = $B.sized_rope_create()
  val read = _page_answer(json, out)
  var appended : $B.builder(0) = $B.create()
  val () = _chunks_into($B.sized_rope_chunks(out), appended)
  val @(text, len) = $B.to_arr(appended)
  val same = literal_end(text, len, 0, pulls) = len
  val () = if same then () else println! ("FAIL: ", json, " did not append ", pulls)
  val () = $A.free<byte>(text)
in
  case+ read of
  | ~Page_read(page_total, page_count) => let
      val right = page_total = total && page_count = count
      val () = if right then () else println! ("FAIL: ", json, " read as ", page_total, " and ", page_count)
    in right && same end
  | ~Page_refused(why) => let
      val made = _which(why)
      val () = println! ("FAIL: ", json, " refused as ", made)
    in false end
end

(* ============================================================
   Run as a program
   ============================================================ *)

fun _copy_from {l,to_l:agz}{c,to_c:pos}{len:nat | len <= c; len <= to_c}{i:nat | i <= len} .<len - i>.
  (from: !$A.arr(byte, l, c), to: !$A.arr(byte, to_l, to_c), len: int len, i: int i): void =
  if i >= len then ()
  else let
    val () = $A.set<byte>(to, i, $A.get<byte>(from, i))
  in _copy_from(from, to, len, i + 1) end

(* The chunks written to the open file: whether all of them were *)
fun _write_chunks {count:nat} .<count>. (fd: !$F.fd, chunks: $B.rope_sized_list(count), written: bool): bool =
  case+ chunks of
  | ~$B.rope_sized_nil() => written
  | ~$B.rope_sized_cons(chunk, used, rest) =>
    if used <= 0 then let
      val () = $A.free<byte>(chunk)
    in _write_chunks(fd, rest, written) end
    else let
      val exact = $A.alloc<byte>(used)
      val () = _copy_from(chunk, exact, used, 0)
      val () = $A.free<byte>(chunk)
      val @(frozen, view) = $A.freeze<byte>(exact)
      val answer = $F.file_write(fd, view, used)
      val () = $A.drop<byte>(frozen, view)
      val () = $A.free<byte>($A.thaw<byte>(frozen))
      val wrote = (case+ answer of | ~$R.ok(_) => true | ~$R.err(_) => false): bool
    in _write_chunks(fd, rest, written && wrote) end

(* The page file dir/gh-search-page-<page>.json made to hold the text: whether it was written whole *)
fn _write_page {dir_len:nat | dir_len < 200} (dir: string dir_len, page: int, text: $B.sized_rope): bool = let
  var path : $B.builder(0) = $B.create()
  val () = $B.bput(path, dir)
  val () = $B.bput(path, "/gh-search-page-")
  val () = $B.put_int(path, page)
  val () = $B.bput(path, ".json")
  val () = $B.put_char(path, 0)
  val @(path_cells, path_len) = $B.to_arr(path)
  val exact = $A.alloc<byte>(path_len)
  val () = _copy_from(path_cells, exact, path_len, 0)
  val () = $A.free<byte>(path_cells)
  val @(path_frozen, path_view) = $A.freeze<byte>(exact)
  val opened = $F.file_open(path_view, path_len, $F.WriteOnly(), $F.CreateOrTruncate(), 420)
  val () = $A.drop<byte>(path_frozen, path_view)
  val () = $A.free<byte>($A.thaw<byte>(path_frozen))
in
  case+ opened of
  | ~$R.err(_) => let
      val () = $B.rope_sized_list_free($B.sized_rope_chunks(text))
    in false end
  | ~$R.ok(fd) => let
      val written = _write_chunks(fd, $B.sized_rope_chunks(text), true)
      val () = $R.discard<int><$F.io_error>($F.file_close(fd))
    in written end
end

(* The items numbered at to stop - 1 appended, each after a comma but the first; the repository of
   number i is bats-lang/repository-<i mod 7> *)
fun _items_from {at,stop:int | at <= stop} .<stop - at>. (out: !$B.sized_rope, at: int at, stop: int stop, first: bool): void =
  if at >= stop then ()
  else let
    val () = if first then () else $B.sized_rope_put(out, 44)
    val () = $B.sized_rope_bput(out, "{\"number\":")
    val () = _number(out, at)
    val () = $B.sized_rope_bput(out, ",\"title\":\"a pull request\",\"repository_url\":\"https://api.github.com/repos/bats-lang/repository-")
    val () = _number(out, at % 7)
    val () = $B.sized_rope_bput(out, "\",\"state\":\"open\"}")
  in _items_from(out, at + 1, stop, false) end

(* What is odd about one page of a planted search *)
datatype odd =
  | Nothing_odd
  | Odd_incomplete
  | Odd_total_one_more
  | Odd_first_item_dropped

fn _is_incomplete (made: odd): bool =
  case+ made of
  | Nothing_odd() => false
  | Odd_incomplete() => true
  | Odd_total_one_more() => false
  | Odd_first_item_dropped() => false

fn _total_of (made: odd, total: int): int =
  case+ made of
  | Nothing_odd() => total
  | Odd_incomplete() => total
  | Odd_total_one_more() => total + 1
  | Odd_first_item_dropped() => total

fn _first_of (made: odd, first: int): int =
  case+ made of
  | Nothing_odd() => first
  | Odd_incomplete() => first
  | Odd_total_one_more() => first
  | Odd_first_item_dropped() => first + 1

(* The pages page to last of a search of total open pull requests, 20 a page, as gh api writes
   each, the page odd_page made odd: whether each was written *)
fun _plant_from {dir_len:nat | dir_len < 200}{page,last:pos | page <= last + 1} .<last + 1 - page>.
  (dir: string dir_len, page: int page, last: int last, total: int, odd_page: int, made: odd): bool =
  if page > last then true
  else let
    val this = (if page = odd_page then made else Nothing_odd()): odd
    val first = g1ofg0(_first_of(this, (page - 1) * 20))
    val bound = (if page * 20 < total then page * 20 else total): int
    val stop = g1ofg0(bound)
    val out = $B.sized_rope_create()
    val () = $B.sized_rope_bput(out, "{\"total_count\":")
    val () = _number(out, _total_of(this, total))
    val () = if _is_incomplete(this) then $B.sized_rope_bput(out, ",\"incomplete_results\":true,\"items\":[")
             else $B.sized_rope_bput(out, ",\"incomplete_results\":false,\"items\":[")
    val () = (if first <= stop then _items_from(out, first, stop, true) else ())
    val () = $B.sized_rope_bput(out, "]}")
    val written = _write_page(dir, page, out)
  in written && _plant_from(dir, page + 1, last, total, odd_page, made) end

(* The pages of a search of total open pull requests (at most 260), page odd_page made odd *)
fn _plant {dir_len:nat | dir_len < 200} (dir: string dir_len, total: int, odd_page: int, made: odd): bool = let
  val pages = g1ofg0((total + 19) / 20)
  val last = (if pages >= 1 then pages else 1): [n:pos] int n
in _plant_from(dir, 1, last, total, odd_page, made) end

(* An argument of the texts first and second joined *)
fn _joined {first_len,second_len:nat | first_len < 2048; second_len < 2048} (first: string first_len, second: string second_len): $P.arg_entry = let
  var out : $B.builder(0) = $B.create()
  val () = $B.bput(out, first)
  val () = $B.bput(out, second)
  val @(cells, length) = $B.into_arr(out)
in @(cells, length) end

(* Whether a program on PATH run with the arguments exited 0 *)
fn _run_ok {program_len:nat | program_len < 4096} (program: string program_len, arguments: $L.listv($P.arg_entry)): bool =
  case+ $P.run_or_fail(program, arguments) of
  | ~$R.ok(output) => let
      val () = $B.rope_sized_list_free($B.sized_rope_chunks(output))
    in true end
  | ~$R.err(failure) => let
      val () = print_chunks($B.sized_rope_chunks($P.run_failure_message(failure)), false)
    in false end

(* A fresh dir with the stand-in gh as bin/gh *)
fn _fresh {dir_len:nat | dir_len < 200} (dir: string dir_len): bool = let
  val removed = _run_ok("rm", $L.list_vt_cons(arg_text("-rf"), $L.list_vt_cons(arg_text("--"), $L.list_vt_cons(arg_text(dir), $L.list_vt_nil()))))
  val made = _run_ok("mkdir", $L.list_vt_cons(arg_text("-p"), $L.list_vt_cons(arg_text("--"), $L.list_vt_cons(_joined(dir, "/bin"), $L.list_vt_nil()))))
  val copied = _run_ok("cp", $L.list_vt_cons(arg_text("dist/debug/gh_stand_in"), $L.list_vt_cons(_joined(dir, "/bin/gh"), $L.list_vt_nil())))
in removed && made && copied end

(* The directory text with a zero after it, as the bytes of an array with the proof of that zero *)
fn _directory_cells {n:nat | n < 524288} (directory: $B.builder(n))
  : [l:agz][cs:$A.cells][k:nat | k < 524288] ($P.NUL_AT(cs, 524288, k) | $A.barr(l, 524288, cs)) = let
  var text = directory
  val () = $B.put_char(text, 0)
  val @(byte_array, length) = $B.to_arr(text)
  val (cells | cell_array) = $A.barr_of_arr(byte_array)
  val (set | cell_array) = $A.barr_set(cell_array, length - 1, 0)
  prval length_ok = $A.setc_len(set, cells)
  prval nul_ok = $A.setc_nth_same(set)
  prval nul = $P.NUL_mk(length_ok, nul_ok)
in (nul | cell_array) end

(* How a program run by a test ended: its exit status, or it did not run to an exit *)
datavtype ended =
  | Exited of (int)
  | Not_exited of ()

(* The program (a path from dir) run in dir with the arguments, bin first on PATH: how it ended,
   its standard output in out and its standard error in error_out *)
fn _run_in {dir_len,program_len:nat | dir_len < 200; program_len < 4096}
  (dir: string dir_len, program: string program_len, arguments: $L.listv($P.arg_entry),
   out: !$B.builder(0) >> $B.builder_v, error_out: !$B.builder(0) >> $B.builder_v): ended = let
  var directory : $B.builder(0) = $B.create()
  val () = $B.bput(directory, dir)
  val (nul | cells) = _directory_cells(directory)
  val @(frozen, view) = $A.barr_freeze(cells)
  val answer = $P.run_status_in_directory_proved(nul | "env", view, 524288,
    $L.list_vt_cons(arg_text("PATH=bin:/usr/bin:/bin"), $L.list_vt_cons(arg_text(program), arguments)))
  val () = $A.cborrow_drop(frozen, view)
  val () = $A.barr_free($A.barr_thaw(frozen))
in
  case+ answer of
  | ~$R.ok(exited) =>
    (case+ exited of
     | ~$P.run_exit_mk(status, output, error_text) => let
         val () = _chunks_into($B.sized_rope_chunks(error_text), error_out)
         val () = _chunks_into($B.sized_rope_chunks(output), out)
       in Exited(status) end)
  | ~$R.err(failure) => let
      val () = $B.rope_sized_list_free($B.sized_rope_chunks($P.run_directory_failure_message(failure)))
    in Not_exited() end
end

(* Whether the program ended with the exit status want; a run that did not end so says how it ended *)
fn _exited_with {dir_len:nat} (dir: string dir_len, made: ended, want: int): bool =
  case+ made of
  | ~Exited(status) =>
    if status = want then true
    else let
      val () = println! ("FAIL ", dir, ": exited ", status, " (", want, " wanted)")
    in false end
  | ~Not_exited() => let
      val () = println! ("FAIL ", dir, ": did not run to an exit (", want, " wanted)")
    in false end

fun _print_text {l:agz}{c:pos}{stop:nat | stop <= c}{i:nat | i <= stop} .<stop - i>.
  (text: !$A.arr(byte, l, c), i: int i, stop: int stop): void =
  if i >= stop then ()
  else let
    val () = print_char(int2char0(byte2int0($A.get<byte>(text, i))))
  in _print_text(text, i + 1, stop) end

fun _has_from {l:agz}{len:nat | len <= 524288}{i:nat | i <= len}{needle_len:nat} .<len - i>.
  (text: !$A.arr(byte, l, 524288), len: int len, i: int i, needle: string needle_len): bool =
  if i >= len then false
  else if literal_end(text, len, i, needle) >= 0 then true
  else _has_from(text, len, i + 1, needle)

(* Whether the standard error text[0, len) is exactly error_text when exact, else holds it and also *)
fn _error_is {l:agz}{len:nat | len <= 524288}{error_len,also_len:nat}
  (exact: bool, text: !$A.arr(byte, l, 524288), len: int len, error_text: string error_len, also: string also_len): bool =
  if exact then literal_end(text, len, 0, error_text) = len
  else _has_from(text, len, 0, error_text) && _has_from(text, len, 0, also)

(* A case that failed says what it saw *)
fn _report {dir_len:nat}{l,le:agz}{len,error_len:nat | len <= 524288; error_len <= 524288}
  (good: bool, dir: string dir_len, text: !$A.arr(byte, l, 524288), len: int len, error_cells: !$A.arr(byte, le, 524288), error_len: int error_len): void =
  if good then ()
  else let
    val () = println! ("FAIL ", dir, ": recheck_list's standard output:")
    val () = _print_text(text, 0, len)
    val () = println! ("FAIL ", dir, ": its standard error:")
  in _print_text(error_cells, 0, error_len) end

(* Runs recheck_list in dir with the arguments and judges it: the exit status is want, its
   standard output is the bytes expected[0, expected_len), and its standard error is the text
   error_text when exact, else holds it and the text also *)
fn _judge {dir_len:nat | dir_len < 200}{le:agz}{ce:pos}{expected_len:nat | expected_len <= ce}{error_len,also_len:nat}
  (dir: string dir_len, arguments: $L.listv($P.arg_entry), want: int, expected: !$A.arr(byte, le, ce), expected_len: int expected_len,
   exact: bool, error_text: string error_len, also: string also_len): bool = let
  var out : $B.builder(0) = $B.create()
  var error_out : $B.builder(0) = $B.create()
  val made = _run_in(dir, "../../../dist/debug/recheck_list", arguments, out, error_out)
  val @(text, len) = $B.to_arr(out)
  val @(error_cells, error_cells_len) = $B.to_arr(error_out)
  val status_right = _exited_with(dir, made, want)
  val output_right = _same_from(text, len, expected, expected_len, 0)
  val error_right = _error_is(exact, error_cells, error_cells_len, error_text, also)
  val good = status_right && output_right && error_right
  val () = _report(good, dir, text, len, error_cells, error_cells_len)
  val () = $A.free<byte>(text)
  val () = $A.free<byte>(error_cells)
in good end

(* The one argument of a case: the repository the stand-in answers *)
fn _arguments (): $L.listv($P.arg_entry) = $L.list_vt_cons(arg_text("example/repository"), $L.list_vt_nil())

(* Runs recheck_list in dir and judges it: refused with exit 1, nothing on standard output, and
   standard error exactly the line error_text *)
fn _refuses {dir_len:nat | dir_len < 200}{error_len:nat} (dir: string dir_len, error_text: string error_len): bool = let
  val nothing = $A.alloc<byte>(1)
  val right = _judge(dir, _arguments(), 1, nothing, 0, true, error_text, "")
  val () = $A.free<byte>(nothing)
in right end

(* The line recheck_list writes for the pull requests numbered 0 to count - 1 of a planted search *)
fn _expected_line (count: int): $B.sized_rope = let
  val out = $B.sized_rope_create()
  val () = $B.sized_rope_bput(out, "pulls=[")
  fun each {at,stop:int | at <= stop} .<stop - at>. (out: !$B.sized_rope, at: int at, stop: int stop): void =
    if at >= stop then ()
    else let
      val () = if at > 0 then $B.sized_rope_put(out, 44)
      val () = $B.sized_rope_bput(out, "{\"repository\":\"bats-lang/repository-")
      val () = _number(out, at % 7)
      val () = $B.sized_rope_bput(out, "\",\"name\":\"repository-")
      val () = _number(out, at % 7)
      val () = $B.sized_rope_bput(out, "\",\"number\":")
      val () = _number(out, at)
      val () = $B.sized_rope_put(out, 125)
    in each(out, at + 1, stop) end
  val stop = g1ofg0(count)
  val () = (if stop >= 0 then each(out, 0, stop) else ())
  val () = $B.sized_rope_bput(out, "]\n")
in out end

(* Runs recheck_list in dir and judges it: listed with exit 0, the line of the pull requests
   numbered 0 to count - 1 on standard output, and nothing on standard error *)
fn _lists {dir_len:nat | dir_len < 200} (dir: string dir_len, count: int): bool = let
  var expected : $B.builder(0) = $B.create()
  val () = _chunks_into($B.sized_rope_chunks(_expected_line(count)), expected)
  val @(cells, len) = $B.to_arr(expected)
  val right = _judge(dir, _arguments(), 0, cells, len, true, "", "")
  val () = $A.free<byte>(cells)
in right end

(* ============================================================
   The cases
   ============================================================ *)

$UNITTEST.run begin

(* A page's pull requests are read in order, each as its repository (what follows the last
   "/repos/"), its name (what follows the repository's last slash) and its number; fields the
   search adds are left alone *)
fn test_a_page_is_read_in_order (): bool =
  _read_as("{\"total_count\":5,\"incomplete_results\":false,\"items\":[{\"number\":100,\"title\":\"x\",\"repository_url\":\"https://api.github.com/repos/bats-lang/quire\"},{\"repository_url\":\"https://api.github.com/repos/o/r.e_p-o9\",\"number\":0},{\"number\":2147483647,\"repository_url\":\"https://example/repos/a/repos/b/c\"},{\"number\":7,\"repository_url\":\"https://example/repos/solo\"}],\"extra\":null}",
    5, 4, "{\"repository\":\"bats-lang/quire\",\"name\":\"quire\",\"number\":100},{\"repository\":\"o/r.e_p-o9\",\"name\":\"r.e_p-o9\",\"number\":0},{\"repository\":\"b/c\",\"name\":\"c\",\"number\":2147483647},{\"repository\":\"solo\",\"name\":\"solo\",\"number\":7}")
  && _read_as("{\"items\":[],\"incomplete_results\":false,\"total_count\":0}", 0, 0, "")

(* A page that answered incomplete_results true is refused as incomplete *)
fn test_an_incomplete_page_is_refused (): bool =
  _refused_as("{\"total_count\":1,\"incomplete_results\":true,\"items\":[]}", 4)

(* A page that is not JSON, or not an object, is not the search's answer *)
fn test_a_page_that_is_not_an_object_is_refused (): bool =
  _unexpected("")
  && _unexpected("{]")
  && _unexpected("null")
  && _unexpected("true")
  && _unexpected("1")
  && _unexpected("\"page\"")
  && _unexpected("[]")
  && _unexpected("{}")

(* A total_count that is not an integer from 0, or missing, is not the answer *)
fn test_a_total_count_that_is_not_a_count_is_refused (): bool =
  _unexpected("{\"total_count\":null,\"incomplete_results\":false,\"items\":[]}")
  && _unexpected("{\"total_count\":true,\"incomplete_results\":false,\"items\":[]}")
  && _unexpected("{\"total_count\":1.5,\"incomplete_results\":false,\"items\":[]}")
  && _unexpected("{\"total_count\":-1,\"incomplete_results\":false,\"items\":[]}")
  && _unexpected("{\"total_count\":\"0\",\"incomplete_results\":false,\"items\":[]}")
  && _unexpected("{\"total_count\":[],\"incomplete_results\":false,\"items\":[]}")
  && _unexpected("{\"total_count\":{},\"incomplete_results\":false,\"items\":[]}")
  && _unexpected("{\"incomplete_results\":false,\"items\":[]}")

(* An incomplete_results that is not a boolean, or missing, is not the answer *)
fn test_an_incomplete_results_that_is_not_a_boolean_is_refused (): bool =
  _unexpected("{\"total_count\":0,\"incomplete_results\":null,\"items\":[]}")
  && _unexpected("{\"total_count\":0,\"incomplete_results\":0,\"items\":[]}")
  && _unexpected("{\"total_count\":0,\"incomplete_results\":\"false\",\"items\":[]}")
  && _unexpected("{\"total_count\":0,\"items\":[]}")

(* items that are not a list, or missing, are not the answer *)
fn test_items_that_are_not_a_list_are_refused (): bool =
  _unexpected("{\"total_count\":0,\"incomplete_results\":false,\"items\":null}")
  && _unexpected("{\"total_count\":0,\"incomplete_results\":false,\"items\":true}")
  && _unexpected("{\"total_count\":0,\"incomplete_results\":false,\"items\":1}")
  && _unexpected("{\"total_count\":0,\"incomplete_results\":false,\"items\":\"x\"}")
  && _unexpected("{\"total_count\":0,\"incomplete_results\":false,\"items\":{}}")
  && _unexpected("{\"total_count\":0,\"incomplete_results\":false}")

(* An item that is not an object is not a pull request, after one that is too *)
fn test_an_item_that_is_not_an_object_is_refused (): bool =
  _unexpected("{\"total_count\":1,\"incomplete_results\":false,\"items\":[null]}")
  && _unexpected("{\"total_count\":1,\"incomplete_results\":false,\"items\":[true]}")
  && _unexpected("{\"total_count\":1,\"incomplete_results\":false,\"items\":[1]}")
  && _unexpected("{\"total_count\":1,\"incomplete_results\":false,\"items\":[\"x\"]}")
  && _unexpected("{\"total_count\":2,\"incomplete_results\":false,\"items\":[{\"number\":1,\"repository_url\":\"https://x/repos/o/r\"},[]]}")

(* An item without a number from 0 is not a pull request *)
fn test_an_item_without_its_number_is_refused (): bool =
  _unexpected("{\"total_count\":1,\"incomplete_results\":false,\"items\":[{\"repository_url\":\"https://x/repos/o/r\"}]}")
  && _unexpected("{\"total_count\":1,\"incomplete_results\":false,\"items\":[{\"number\":\"1\",\"repository_url\":\"https://x/repos/o/r\"}]}")
  && _unexpected("{\"total_count\":1,\"incomplete_results\":false,\"items\":[{\"number\":-1,\"repository_url\":\"https://x/repos/o/r\"}]}")

(* An item without a repository_url string of /repos/<owner>/<name> is not a pull request: it
   is missing or of another kind, has no /repos/, nothing after it, no name after the last slash,
   or a byte a repository is not made of *)
fn test_an_item_without_its_repository_is_refused (): bool =
  _unexpected("{\"total_count\":1,\"incomplete_results\":false,\"items\":[{\"number\":1}]}")
  && _unexpected("{\"total_count\":1,\"incomplete_results\":false,\"items\":[{\"number\":1,\"repository_url\":null}]}")
  && _unexpected("{\"total_count\":1,\"incomplete_results\":false,\"items\":[{\"number\":1,\"repository_url\":true}]}")
  && _unexpected("{\"total_count\":1,\"incomplete_results\":false,\"items\":[{\"number\":1,\"repository_url\":1}]}")
  && _unexpected("{\"total_count\":1,\"incomplete_results\":false,\"items\":[{\"number\":1,\"repository_url\":[]}]}")
  && _unexpected("{\"total_count\":1,\"incomplete_results\":false,\"items\":[{\"number\":1,\"repository_url\":{}}]}")
  && _unexpected("{\"total_count\":1,\"incomplete_results\":false,\"items\":[{\"number\":1,\"repository_url\":\"https://x/o/r\"}]}")
  && _unexpected("{\"total_count\":1,\"incomplete_results\":false,\"items\":[{\"number\":1,\"repository_url\":\"/repo\"}]}")
  && _unexpected("{\"total_count\":1,\"incomplete_results\":false,\"items\":[{\"number\":1,\"repository_url\":\"https://x/repos/\"}]}")
  && _unexpected("{\"total_count\":1,\"incomplete_results\":false,\"items\":[{\"number\":1,\"repository_url\":\"https://x/repos/o/\"}]}")
  && _unexpected("{\"total_count\":1,\"incomplete_results\":false,\"items\":[{\"number\":1,\"repository_url\":\"https://x/repos/o w/r\"}]}")
  && _unexpected("{\"total_count\":1,\"incomplete_results\":false,\"items\":[{\"number\":1,\"repository_url\":\"https://x/repos/o/r\\\"\"}]}")

(* 250 open pull requests on 13 pages of 20 (the last of 10) are listed, all of them in order *)
fn test_250_pull_requests_are_listed_in_order (): bool = let
  val dir = "build/recheck-list-tests/listed-250"
  val ready = _fresh(dir) && _plant(dir, 250, 0, Nothing_odd())
in ready && _lists(dir, 250) end

(* No open pull request is the empty list *)
fn test_no_pull_request_is_the_empty_list (): bool = let
  val dir = "build/recheck-list-tests/none"
  val ready = _fresh(dir) && _plant(dir, 0, 0, Nothing_odd())
in ready && _lists(dir, 0) end

(* 257 open pull requests are one more than a matrix holds: refused *)
fn test_257_pull_requests_are_refused (): bool = let
  val dir = "build/recheck-list-tests/too-many"
  val ready = _fresh(dir) && _plant(dir, 257, 0, Nothing_odd())
in ready && _refuses(dir, "recheck_list: 257 open pull requests, and a matrix has at most 256 entries\n") end

(* A page that answered incomplete_results true (the second) is refused *)
fn test_an_incomplete_search_is_refused (): bool = let
  val dir = "build/recheck-list-tests/incomplete"
  val ready = _fresh(dir) && _plant(dir, 250, 2, Odd_incomplete())
in ready && _refuses(dir, "recheck_list: the search answered incomplete_results true: run again\n") end

(* Pages that disagree on total_count (the third says 251) are refused *)
fn test_pages_that_disagree_are_refused (): bool = let
  val dir = "build/recheck-list-tests/disagree"
  val ready = _fresh(dir) && _plant(dir, 250, 3, Odd_total_one_more())
in ready && _refuses(dir, "recheck_list: the pages of the search disagree on total_count (250, 251): run again\n") end

(* A short last page (one pull request fewer than total_count) is refused *)
fn test_a_short_last_page_is_refused (): bool = let
  val dir = "build/recheck-list-tests/short"
  val ready = _fresh(dir) && _plant(dir, 250, 13, Odd_first_item_dropped())
in ready && _refuses(dir, "recheck_list: the pages list 249 pull requests and the search counts 250: run again\n") end

(* gh that could not read a page (the second is missing) is refused, with gh's message *)
fn test_a_page_gh_could_not_read_is_refused (): bool = let
  val dir = "build/recheck-list-tests/gh-failed"
  val ready = _fresh(dir) && _plant(dir, 30, 0, Nothing_odd())
  val removed = ready && _run_ok("rm", $L.list_vt_cons(_joined(dir, "/gh-search-page-2.json"), $L.list_vt_nil()))
  val nothing = $A.alloc<byte>(1)
  val first = _judge(dir, _arguments(), 1, nothing, 0, false,
    "gh stand-in: there is no such page\n", "exited with status 1\n")
  val second = _judge(dir, _arguments(), 1, nothing, 0, false,
    "\nrecheck_list: gh could not read page 2 of the search, as its message above says: nothing is listed\n", "next step: ")
  val () = $A.free<byte>(nothing)
in removed && first && second end

(* A page longer than 1048576 bytes is refused, never cut *)
fn test_a_page_too_long_is_refused (): bool = let
  val dir = "build/recheck-list-tests/too-long"
  val ready = _fresh(dir)
  val written = ready && _run_ok("dd", $L.list_vt_cons(arg_text("if=/dev/zero"), $L.list_vt_cons(_joined("of=", "build/recheck-list-tests/too-long/gh-search-page-1.json"),
    $L.list_vt_cons(arg_text("bs=1000"), $L.list_vt_cons(arg_text("count=1049"), $L.list_vt_nil())))))
in written && _refuses(dir, "recheck_list: page 1 of the search is longer than 1048576 bytes, the most a page is read into: nothing is listed\n") end

(* A page that is not JSON is refused as not the search's answer *)
fn test_a_page_that_is_not_json_is_refused (): bool = let
  val dir = "build/recheck-list-tests/not-json"
  val ready = _fresh(dir)
  val out = $B.sized_rope_create()
  val () = $B.sized_rope_bput(out, "{]")
  val page_written = _write_page(dir, 1, out)
in ready && page_written && _refuses(dir, "recheck_list: page 1 of the search is not its answer (an object with a number total_count, a boolean incomplete_results and a list items, each an object with a number number and a string repository_url of /repos/<owner>/<name>): nothing is listed\n") end

(* No argument, or two, are not taken: exit 2 and the usage *)
fn test_other_arguments_are_not_taken (): bool = let
  val dir = "build/recheck-list-tests/usage"
  val ready = _fresh(dir)
  val nothing = $A.alloc<byte>(1)
  val none = _judge(dir, $L.list_vt_nil(), 2, nothing, 0, true, "usage: recheck_list REPOSITORY\n", "")
  val two = _judge(dir, $L.list_vt_cons(arg_text("example/repository"), $L.list_vt_cons(arg_text("extra"), $L.list_vt_nil())),
    2, nothing, 0, true, "usage: recheck_list REPOSITORY\n", "")
  val () = $A.free<byte>(nothing)
in ready && none && two end

(* The stand-in gh refuses a call recheck_list does not make (exit 3): another command, a page of
   four digits, and a page that is not digits *)
fn test_the_stand_in_refuses_other_calls (): bool = let
  val dir = "build/recheck-list-tests/stand-in"
  val ready = _fresh(dir)
  var out_one : $B.builder(0) = $B.create()
  var error_one : $B.builder(0) = $B.create()
  val other = _run_in(dir, "bin/gh", $L.list_vt_cons(arg_text("pr"), $L.list_vt_cons(arg_text("list"), $L.list_vt_nil())), out_one, error_one)
  val @(out_one_text, _) = $B.to_arr(out_one)
  val @(error_one_text, _) = $B.to_arr(error_one)
  val () = $A.free<byte>(out_one_text)
  val () = $A.free<byte>(error_one_text)
  var out_two : $B.builder(0) = $B.create()
  var error_two : $B.builder(0) = $B.create()
  val long_page = _run_in(dir, "bin/gh", $L.list_vt_cons(arg_text("api"), $L.list_vt_cons(arg_text("-X"), $L.list_vt_cons(arg_text("GET"),
    $L.list_vt_cons(arg_text("search/issues"), $L.list_vt_cons(arg_text("-f"), $L.list_vt_cons(arg_text("q=repo:example/repository is:pr is:open archived:false"),
    $L.list_vt_cons(arg_text("-f"), $L.list_vt_cons(arg_text("sort=created"), $L.list_vt_cons(arg_text("-f"), $L.list_vt_cons(arg_text("order=asc"),
    $L.list_vt_cons(arg_text("-F"), $L.list_vt_cons(arg_text("per_page=20"), $L.list_vt_cons(arg_text("-F"), $L.list_vt_cons(arg_text("page=1000"),
    $L.list_vt_nil())))))))))))))), out_two, error_two)
  val @(out_two_text, _) = $B.to_arr(out_two)
  val @(error_two_text, _) = $B.to_arr(error_two)
  val () = $A.free<byte>(out_two_text)
  val () = $A.free<byte>(error_two_text)
  var out_three : $B.builder(0) = $B.create()
  var error_three : $B.builder(0) = $B.create()
  val not_digits = _run_in(dir, "bin/gh", $L.list_vt_cons(arg_text("api"), $L.list_vt_cons(arg_text("-X"), $L.list_vt_cons(arg_text("GET"),
    $L.list_vt_cons(arg_text("search/issues"), $L.list_vt_cons(arg_text("-f"), $L.list_vt_cons(arg_text("q=repo:example/repository is:pr is:open archived:false"),
    $L.list_vt_cons(arg_text("-f"), $L.list_vt_cons(arg_text("sort=created"), $L.list_vt_cons(arg_text("-f"), $L.list_vt_cons(arg_text("order=asc"),
    $L.list_vt_cons(arg_text("-F"), $L.list_vt_cons(arg_text("per_page=20"), $L.list_vt_cons(arg_text("-F"), $L.list_vt_cons(arg_text("page=1x"),
    $L.list_vt_nil())))))))))))))), out_three, error_three)
  val @(out_three_text, _) = $B.to_arr(out_three)
  val @(error_three_text, _) = $B.to_arr(error_three)
  val () = $A.free<byte>(out_three_text)
  val () = $A.free<byte>(error_three_text)
  val other_right = _exited_with(dir, other, 3)
  val long_right = _exited_with(dir, long_page, 3)
  val digits_right = _exited_with(dir, not_digits, 3)
in ready && other_right && long_right && digits_right end

end
