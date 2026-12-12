(* gh_stand_in -- the gh of recheck_list's tests (bats-lang/repository-prototype#1058): a test
   puts a copy of it named gh in the bin directory of a case and runs recheck_list there with that
   directory first on PATH. It answers the call recheck_list makes for the repository
   example/repository, with these arguments exactly:

   api -X GET search/issues -f q=repo:example/repository is:pr is:open archived:false -f
   sort=created -f order=asc -F per_page=20 -F page=N (N one to three digits): prints the file
   gh-search-page-N.json of its current directory (with cat), or fails with exit 1 when there is
   none.

   Any other call is refused with exit 3. *)

#include "share/atspre_staload.hats"

#use array as A
#use arith as AR
#use builder as B
#use env as E
#use list as L
#use process as P
#use result as R

staload "recheck_list.sats"

(* args[at, stop) appended to out, a zero byte as a space *)
fun _spaced {l:agz}{stop:nat | stop <= 4096}{at:nat | at <= stop}{m:nat | m + (stop - at) <= 524288} .<stop - at>.
  (args: !$A.arr(byte, l, 4096), stop: int stop, at: int at, out: !$B.builder(m) >> $B.builder(m + (stop - at))): void =
  if at >= stop then ()
  else let
    val byte_value = byte2int0($A.get<byte>(args, at))
    val () = $B.put_char(out, $AR.low_byte(if byte_value = 0 then 32 else byte_value))
  in _spaced(args, stop, at + 1, out) end

(* Whether text[i, stop) is all decimal digits *)
fun _digits {l:agz}{c:pos}{stop:nat | stop <= c}{i:nat | i <= stop} .<stop - i>.
  (text: !$A.arr(byte, l, c), stop: int stop, i: int i): bool =
  if i >= stop then true
  else let
    val byte_value = byte2int0($A.get<byte>(text, i))
  in
    if byte_value >= 48 && byte_value <= 57 then _digits(text, stop, i + 1) else false
  end

(* text[i, stop) appended to out *)
fun _page_name {l:agz}{c:pos}{stop:nat | stop <= c}{i:nat | i <= stop}{m:nat | m + (stop - i) <= 524288} .<stop - i>.
  (out: !$B.builder(m) >> $B.builder(m + (stop - i)), text: !$A.arr(byte, l, c), i: int i, stop: int stop): void =
  if i >= stop then ()
  else let
    val () = $B.put_byte(out, $AR.low_byte(byte2int0($A.get<byte>(text, i))))
  in _page_name(out, text, i + 1, stop) end

(* The page whose number is text[start, stop) printed: the exit status *)
fn _print_page {l:agz}{c:pos}{stop:nat | stop <= c}{start:nat | start <= stop; stop - start <= 3}
  (text: !$A.arr(byte, l, c), start: int start, stop: int stop): int = let
  var path : $B.builder(0) = $B.create()
  val () = $B.bput(path, "gh-search-page-")
  val () = _page_name(path, text, start, stop)
  val () = $B.bput(path, ".json")
  val @(cells, length) = $B.into_arr(path)
in
  case+ $P.run_or_fail("cat", $L.list_vt_cons(@(cells, length), $L.list_vt_nil())) of
  | ~$R.ok(output) => let
      val () = print_chunks($B.sized_rope_chunks(output), false)
    in 0 end
  | ~$R.err(failure) => let
      val () = $B.rope_sized_list_free($B.sized_rope_chunks($P.run_failure_message(failure)))
      val () = prerrln! ("gh stand-in: there is no such page")
    in 1 end
end

(* The call whose arguments are text[0, len), joined by spaces, answered: the exit status *)
fn _status_of {l:agz}{c:pos}{len:nat | len <= c} (text: !$A.arr(byte, l, c), len: int len): int = let
  val page_start = literal_end(text, len, 0, "api -X GET search/issues -f q=repo:example/repository is:pr is:open archived:false -f sort=created -f order=asc -F per_page=20 -F page=")
in
  if page_start < 0 then 3
  else if page_start >= len then 3
  else if len - page_start > 3 then 3
  else if _digits(text, len, page_start) then _print_page(text, page_start, len)
  else 3
end

(* The call answered: the exit status *)
fn _answer {l:agz}{count:nat | count <= 4096} (args: !$A.arr(byte, l, 4096), count: int count): int = let
  val program_end = zero_from(args, count, 0)
  val [first:int] first = (if program_end < count then program_end + 1 else count): [first:nat | first <= count] int first
  val last = (if count > first then count - 1 else first): [last:nat | first <= last; last <= count] int last
  var record : $B.builder(0) = $B.create()
  val () = _spaced(args, last, first, record)
  val @(text, len) = $B.into_arr(record)
  val status = _status_of(text, len)
  val () = $A.free<byte>(text)
in status end

implement main0 () = let
  val args = $A.alloc<byte>(4096)
  val count = $R.option_unwrap_or<[k:nat | k <= 4096] int k>($E.args_read(args, 4096), 0)
  val status = _answer(args, count)
  val () = $A.free<byte>(args)
  val () = if status = 3 then prerrln! ("gh stand-in: a call it does not answer")
in
  if status = 0 then () else exit_void(status)
end
