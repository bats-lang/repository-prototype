(* changes -- the workflow files a pull request changes, the diff the row scratch-run reads
   (bats-lang/repository-prototype#935, step 1 of #915). Keyword: text-lint changes.

   Two checkouts of the repository the pull request is for, each with its history: the base
   directory (the base commit) and the head directory (the pull request's head). git fetches the
   head directory's HEAD into the base directory (its objects only: no tag, no ref moved), then
   writes to the changes file the diff of the merge base of the base commit and the head commit
   with the head commit (git's BASE...HEAD), with renames found (-M), no colour, and only the
   files under .github/workflows/. The merge base is what makes it the pull request's own
   changes: a change the base branch made after the pull request left it is not in the diff.
   git reads the paths as git -C does: the head directory and the changes file, when relative,
   are taken from the base directory. Both runs of git are process's run_or_fail: its standard
   output is dropped and a run that does not succeed says on standard error how it ended; no shell
   runs, and git reaches no network (the head directory is a path). *)

#include "share/atspre_staload.hats"

#use array as A
#use builder as B
#use list as L
#use process as P
#use result as R

staload "support.sats"

(* A text as one argument *)
#pub fn text_argument {text_len:nat | text_len <= 4096} (text: string text_len): $P.arg_entry

implement text_argument (text) = let
  var out : $B.builder(0) = $B.create()
  val () = $B.bput(out, text)
  val @(array, used) = $B.to_arr(out)
in @(array, used) end

(* leading, then bytes[start, stop), as one argument *)
#pub fn range_argument {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n; stop - start <= 4096}
  {leading_len:nat | leading_len <= 4096}
  (leading: string leading_len, bytes: !$A.borrow(byte, l, n), start: int start, stop: int stop)
  : $P.arg_entry

implement range_argument (leading, bytes, start, stop) = let
  var out : $B.builder(0) = $B.create()
  val () = $B.bput(out, leading)
  val () = put_range(bytes, start, stop, out)
  val @(array, used) = $B.to_arr(out)
in @(array, used) end

(* A program on PATH (or a path) run with the arguments (process's run_or_fail: the program is
   argv[0]), its standard output dropped: whether it succeeded. A run that did not succeed says
   how it ended on standard error, with process's one message (run_failure_message). *)
#pub fn run_ok {program_len:nat | program_len < 524288}
  (program: string program_len, arguments: $L.listv($P.arg_entry)): bool

implement run_ok (program, arguments) =
  case+ $P.run_or_fail(program, arguments) of
  | ~$R.ok(output) => let
      val () = discard_rope(output)
    in true end
  | ~$R.err(failure) => let
      val () = print_rope_to(Standard_error(), $P.run_failure_message(failure))
    in false end

(* The diff of the workflow files the pull request changes written to the changes file, from the
   base directory directory[directory_start, directory_stop), the head directory
   head_directory[...], the base commit base[...], the head commit head[...] and the changes file
   changes[...]: whether both runs of git succeeded (run_ok says on standard error how one did not) *)
#pub fn workflow_changes {directory_location,head_directory_location,base_location,head_location,changes_location:agz}
  {directory_size,head_directory_size,base_size,head_size,changes_size:pos}
  {directory_start,directory_stop:nat | directory_start <= directory_stop; directory_stop <= directory_size; directory_stop - directory_start <= 4096}
  {head_directory_start,head_directory_stop:nat | head_directory_start <= head_directory_stop; head_directory_stop <= head_directory_size; head_directory_stop - head_directory_start <= 4096}
  {base_start,base_stop:nat | base_start <= base_stop; base_stop <= base_size; base_stop - base_start <= 4096}
  {head_start,head_stop:nat | head_start <= head_stop; head_stop <= head_size; head_stop - head_start <= 4096}
  {changes_start,changes_stop:nat | changes_start <= changes_stop; changes_stop <= changes_size; changes_stop - changes_start <= 4096}
  (directory: !$A.borrow(byte, directory_location, directory_size), directory_start: int directory_start, directory_stop: int directory_stop,
   head_directory: !$A.borrow(byte, head_directory_location, head_directory_size), head_directory_start: int head_directory_start, head_directory_stop: int head_directory_stop,
   base: !$A.borrow(byte, base_location, base_size), base_start: int base_start, base_stop: int base_stop,
   head: !$A.borrow(byte, head_location, head_size), head_start: int head_start, head_stop: int head_stop,
   changes: !$A.borrow(byte, changes_location, changes_size), changes_start: int changes_start, changes_stop: int changes_stop): bool

implement workflow_changes (directory, directory_start, directory_stop, head_directory,
  head_directory_start, head_directory_stop, base, base_start, base_stop, head, head_start, head_stop,
  changes, changes_start, changes_stop) = let
  val fetched = run_ok("git",
    $L.list_vt_cons(text_argument("-C"),
    $L.list_vt_cons(range_argument("", directory, directory_start, directory_stop),
    $L.list_vt_cons(text_argument("fetch"),
    $L.list_vt_cons(text_argument("--quiet"),
    $L.list_vt_cons(text_argument("--no-tags"),
    $L.list_vt_cons(range_argument("", head_directory, head_directory_start, head_directory_stop),
    $L.list_vt_cons(text_argument("HEAD"), $L.list_vt_nil()))))))))
in
  if ~fetched then false
  else let
    var range : $B.builder(0) = $B.create()
    val () = put_range(base, base_start, base_stop, range)
    val () = $B.bput(range, "...")
    val () = put_range(head, head_start, head_stop, range)
    val @(range_array, range_used) = $B.to_arr(range)
  in
    run_ok("git",
      $L.list_vt_cons(text_argument("-C"),
      $L.list_vt_cons(range_argument("", directory, directory_start, directory_stop),
      $L.list_vt_cons(text_argument("diff"),
      $L.list_vt_cons(text_argument("-M"),
      $L.list_vt_cons(text_argument("--no-color"),
      $L.list_vt_cons(range_argument("--output=", changes, changes_start, changes_stop),
      $L.list_vt_cons(@(range_array, range_used),
      $L.list_vt_cons(text_argument("--"),
      $L.list_vt_cons(text_argument(".github/workflows/"), $L.list_vt_nil()))))))))))
  end
end
