(* gh_stand_in -- the gh of supersede's tests (bats-lang/repository-prototype#522): a test puts a
   copy of it named gh in the bin directory of a case and runs supersede there with that
   directory first on PATH. It answers the calls supersede makes for the repository
   example/repository and the workflow check.yml, with these arguments exactly:

   run list --repo example/repository --workflow check.yml --event merge_group
   --limit 100 --json databaseId,headBranch,headSha,status: prints the file gh-runs.json of its
   current directory (with cat), or fails when there is none; with --status S before --limit (S
   queued or in_progress) the file gh-runs-S.json, so a case can plant two listings by status
   that both lack a run, as GitHub's do for some seconds after its status changes (#1251).

   run cancel ID --repo example/repository: exits 0, or 1 when the file gh-finished-ID exists
   (the run finished before it could be cancelled).

   Any other call is refused with exit 3. *)

#include "share/atspre_staload.hats"

#use array as A
#use arith as AR
#use builder as B
#use env as E
#use list as L
#use result as R

staload "supersede.sats"

(* args[at, stop) appended to out, a zero byte as a space *)
fun _spaced {l:agz}{stop:nat | stop <= 4096}{at:nat | at <= stop}{m:nat | m + (stop - at) <= 524288} .<stop - at>.
  (args: !$A.arr(byte, l, 4096), stop: int stop, at: int at, out: !$B.builder(m) >> $B.builder(m + (stop - at))): void =
  if at >= stop then ()
  else let
    val byte_value = byte2int0($A.get<byte>(args, at))
    val () = $B.put_char(out, $AR.low_byte(if byte_value = 0 then 32 else byte_value))
  in _spaced(args, stop, at + 1, out) end

(* A listing: the file of the name printed *)
fn _list {name_len:nat | name_len <= 100} (name: string name_len): int = let
  val listed = run_ok("cat", $L.list_vt_cons(arg_text(name), $L.list_vt_nil()), true)
in
  if listed then 0
  else let
    val () = prerrln! ("gh stand-in: there is no ", name)
  in 1 end
end

(* The cancel of the run whose id is record[start, stop): refused when gh-finished-<id> exists *)
fn _cancel {l:agz}{start,stop:nat | start <= stop; stop <= 524288}
  (record: !$A.arr(byte, l, 524288), start: int start, stop: int stop): int = let
  val absent = (if stop - start <= 100 then
                  run_ok("test", $L.list_vt_cons(arg_text("!"), $L.list_vt_cons(arg_text("-e"),
                    $L.list_vt_cons(arg_cells("gh-finished-", record, start, stop), $L.list_vt_nil()))), false)
                else false): bool
in
  if absent then 0
  else let
    val () = prerr! ("gh stand-in: run ")
    val () = prerr_text(record, start, stop)
    val () = prerrln! (" has already finished")
  in 1 end
end

(* A call it does not answer, refused: exit 3 *)
fn _unanswered {l:agz}{len:nat | len <= 524288} (text: !$A.arr(byte, l, 524288), len: int len): int = let
  val () = prerr! ("gh stand-in: a call it does not answer: gh ")
  val () = prerr_text(text, 0, len)
  val () = prerrln! ()
in 3 end

(* The call run cancel whose id starts at cancel_start of text[0, len), answered: the exit status *)
fn _cancel_call {l:agz}{len:nat | len <= 524288}{cancel_start:nat | cancel_start <= len}
  (text: !$A.arr(byte, l, 524288), len: int len, cancel_start: int cancel_start): int = let
  val id_end = digits_end(text, len, cancel_start)
  val repository_end = literal_at(text, len, id_end, " --repo example/repository")
in
  case+ repository_end of
  | ~Place_at(after) =>
    if id_end > cancel_start && after = len then _cancel(text, cancel_start, id_end) else _unanswered(text, len)
  | ~No_place() => _unanswered(text, len)
end

(* The call whose arguments are text[0, len), joined by spaces, answered: the exit status *)
fn _status_of {l:agz}{len:nat | len <= 524288} (text: !$A.arr(byte, l, 524288), len: int len): int =
  if text_is(text, len, "run list --repo example/repository --workflow check.yml --event merge_group --limit 100 --json databaseId,headBranch,headSha,status") then _list("gh-runs.json")
  else if text_is(text, len, "run list --repo example/repository --workflow check.yml --event merge_group --status queued --limit 100 --json databaseId,headBranch,headSha,status") then _list("gh-runs-queued.json")
  else if text_is(text, len, "run list --repo example/repository --workflow check.yml --event merge_group --status in_progress --limit 100 --json databaseId,headBranch,headSha,status") then _list("gh-runs-in_progress.json")
  else
    (case+ literal_at(text, len, 0, "run cancel ") of
     | ~Place_at(cancel_start) => _cancel_call(text, len, cancel_start)
     | ~No_place() => _unanswered(text, len))

(* The call answered: the exit status *)
fn _answer {l:agz}{count:nat | count <= 4096} (args: !$A.arr(byte, l, 4096), count: int count): int = let
  val program_end = byte_from(args, count, 0, 0)
  val [first:int] first = (if program_end < count then program_end + 1 else count): [first:nat | first <= count] int first
  val last = (if count > first then count - 1 else first): [last:nat | first <= last; last <= count] int last
  var record : $B.builder(0) = $B.create()
  val () = _spaced(args, last, first, record)
  val @(text, len) = $B.to_arr(record)
  val status = _status_of(text, len)
  val () = $A.free<byte>(text)
in status end

implement main0 () = let
  val args = $A.alloc<byte>(4096)
  val count = $R.option_unwrap_or<[k:nat | k <= 4096] int k>($E.args_read(args, 4096), 0)
  val status = _answer(args, count)
  val () = $A.free<byte>(args)
in
  if status = 0 then () else exit_void(status)
end
