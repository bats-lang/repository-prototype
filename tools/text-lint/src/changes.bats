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
   are taken from the base directory. Both runs of git share this process's streams; no shell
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
fn _range_argument {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n; stop - start <= 4096}
  {leading_len:nat | leading_len <= 4096}
  (leading: string leading_len, bytes: !$A.borrow(byte, l, n), start: int start, stop: int stop)
  : $P.arg_entry = let
  var out : $B.builder(0) = $B.create()
  val () = $B.bput(out, leading)
  val () = put_range(bytes, start, stop, out)
  val @(array, used) = $B.to_arr(out)
in @(array, used) end

(* The program (a name looked up on PATH) with the arguments (the program's own name is added
   first), its streams this process's: whether it ran and exited with status 0. Every other
   outcome is said on standard error in one line, with its number and what to do next: the
   program could not be started (the errno of the spawn), it exited with another status (its own
   words are above), a signal ended it, the wait failed (its errno), or waitpid answered a status
   that is neither an exit nor a signal. *)
#pub fn program_succeeds {program_len:nat | program_len <= 4096}
  (program: string program_len, arguments: $L.listv($P.arg_entry)): bool

implement program_succeeds (program, arguments) = let
  val @(nul | path) = $P.path_of_string_proved(program)
  val @(frozen, view) = $A.barr_freeze(path)
  val spawned = $P.spawn_inherit_env_with_proved(nul | view,
    $L.list_vt_cons(text_argument(program), arguments), $L.list_vt_nil(),
    $P.inherit(), $P.inherit(), $P.inherit())
  val () = $A.cborrow_drop(frozen, view)
  val () = $A.barr_free($A.barr_thaw(frozen))
in
  case+ spawned of
  | ~$R.err(errno) => let
      val () = prerrln! ("text-lint: ", program, " could not be started, errno ", errno,
        ": check that ", program, " is installed and on PATH")
    in false end
  | ~$R.ok(started) => let
      val+ ~$P.spawn_pipes_mk(child, input, output, errors) = started
      val () = $P.pipe_end_close(input)
      val () = $P.pipe_end_close(output)
      val () = $P.pipe_end_close(errors)
    in
      case+ $P.child_wait_outcome(child) of
      | ~$P.child_exited(code) =>
        if code = 0 then true
        else let
          val () = prerrln! ("text-lint: ", program, " exited with status ", code,
            ": its own error is above")
        in false end
      | ~$P.child_signaled(signal) => let
          val () = prerrln! ("text-lint: ", program, " was ended by signal ", signal,
            ": run the command again, and look for what killed it (the runner's memory or time limit)")
        in false end
      | ~$P.child_wait_failed(errno) => let
          val () = prerrln! ("text-lint: waiting for ", program, " failed, errno ", errno,
            ": its outcome is not known; run the command again")
        in false end
      | ~$P.child_wait_unexpected(status) => let
          val () = prerrln! ("text-lint: waitpid answered ", status, " for ", program,
            ", which text-lint does not know (neither an exit nor a signal): file a bug of the process package")
        in false end
    end
end

(* The diff of the workflow files the pull request changes written to the changes file, from the
   base directory directory[directory_start, directory_stop), the head directory
   head_directory[...], the base commit base[...], the head commit head[...] and the changes file
   changes[...]: whether both runs of git succeeded (program_succeeds says on standard error how one did not) *)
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
  val fetched = program_succeeds("git",
    $L.list_vt_cons(text_argument("-C"),
    $L.list_vt_cons(_range_argument("", directory, directory_start, directory_stop),
    $L.list_vt_cons(text_argument("fetch"),
    $L.list_vt_cons(text_argument("--quiet"),
    $L.list_vt_cons(text_argument("--no-tags"),
    $L.list_vt_cons(_range_argument("", head_directory, head_directory_start, head_directory_stop),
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
    program_succeeds("git",
      $L.list_vt_cons(text_argument("-C"),
      $L.list_vt_cons(_range_argument("", directory, directory_start, directory_stop),
      $L.list_vt_cons(text_argument("diff"),
      $L.list_vt_cons(text_argument("-M"),
      $L.list_vt_cons(text_argument("--no-color"),
      $L.list_vt_cons(_range_argument("--output=", changes, changes_start, changes_stop),
      $L.list_vt_cons(@(range_array, range_used),
      $L.list_vt_cons(text_argument("--"),
      $L.list_vt_cons(text_argument(".github/workflows/"), $L.list_vt_nil()))))))))))
  end
end
