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

(* How a run of a program ended, each outcome its own constructor: it exited with status 0; it could
   not be started (the spawn's errno); it exited with another status; a signal ended it (the
   signal's number); the wait for it failed (the errno); waitpid answered a status that is neither
   an exit nor a signal; or it could not enter the directory it was to run in (chdir's errno).
   _put_what and _put_step match every constructor, so an end added without words or without a
   step does not type-check. *)
#pub datatype run_end =
  | Run_succeeded of ()
  | Run_not_started of (int)
  | Run_exited of (int)
  | Run_signaled of (int)
  | Run_wait_failed of (int)
  | Run_wait_unexpected of (int)
  | Run_directory_failed of (int)

(* The run's end of a waited child's outcome; the outcome is consumed *)
#pub fn run_end_of (outcome: $P.child_outcome): run_end

implement run_end_of (outcome) =
  case+ outcome of
  | ~$P.child_exited(code) => if code = 0 then Run_succeeded() else Run_exited(code)
  | ~$P.child_signaled(signal) => Run_signaled(signal)
  | ~$P.child_wait_failed(errno) => Run_wait_failed(errno)
  | ~$P.child_wait_unexpected(status) => Run_wait_unexpected(status)

(* What failed, for each end of a run that is not a success *)
fn _put_what {program_len:nat} (program: string program_len, ending: run_end, out: !$B.sized_rope): void =
  case+ ending of
  | Run_succeeded() => ()
  | Run_not_started(errno) => let
      val () = $B.sized_rope_bput(out, program)
      val () = $B.sized_rope_bput(out, " could not be started, errno ")
    in put_number(out, errno) end
  | Run_exited(code) => let
      val () = $B.sized_rope_bput(out, program)
      val () = $B.sized_rope_bput(out, " exited with status ")
    in put_number(out, code) end
  | Run_signaled(signal) => let
      val () = $B.sized_rope_bput(out, program)
      val () = $B.sized_rope_bput(out, " was ended by signal ")
    in put_number(out, signal) end
  | Run_wait_failed(errno) => let
      val () = $B.sized_rope_bput(out, "waiting for ")
      val () = $B.sized_rope_bput(out, program)
      val () = $B.sized_rope_bput(out, " failed, errno ")
    in put_number(out, errno) end
  | Run_wait_unexpected(status) => let
      val () = $B.sized_rope_bput(out, "waitpid answered ")
      val () = put_number(out, status)
      val () = $B.sized_rope_bput(out, " for ")
      val () = $B.sized_rope_bput(out, program)
    in $B.sized_rope_bput(out, ", which is neither an exit nor a signal") end
  | Run_directory_failed(errno) => let
      val () = $B.sized_rope_bput(out, program)
      val () = $B.sized_rope_bput(out, " could not enter its directory, errno ")
    in put_number(out, errno) end

(* How the program ended, in words: the copy for standard error *)
fn _prerr_what {program_len:nat} (program: string program_len, ending: run_end, out: !$B.sized_rope): void =
  case+ ending of
  | Run_succeeded() => ()
  | Run_not_started(errno) => let
      val () = $B.sized_rope_bput(out, program)
      val () = $B.sized_rope_bput(out, " could not be started, errno ")
    in put_number(out, errno) end
  | Run_exited(code) => let
      val () = $B.sized_rope_bput(out, program)
      val () = $B.sized_rope_bput(out, " exited with status ")
    in put_number(out, code) end
  | Run_signaled(signal) => let
      val () = $B.sized_rope_bput(out, program)
      val () = $B.sized_rope_bput(out, " was ended by signal ")
    in put_number(out, signal) end
  | Run_wait_failed(errno) => let
      val () = $B.sized_rope_bput(out, "waiting for ")
      val () = $B.sized_rope_bput(out, program)
      val () = $B.sized_rope_bput(out, " failed, errno ")
    in put_number(out, errno) end
  | Run_wait_unexpected(status) => let
      val () = $B.sized_rope_bput(out, "waitpid answered ")
      val () = put_number(out, status)
      val () = $B.sized_rope_bput(out, " for ")
      val () = $B.sized_rope_bput(out, program)
    in $B.sized_rope_bput(out, ", which is neither an exit nor a signal") end
  | Run_directory_failed(errno) => let
      val () = $B.sized_rope_bput(out, program)
      val () = $B.sized_rope_bput(out, " could not enter its directory, errno ")
    in put_number(out, errno) end

(* The step to take, for each end of a run that is not a success *)
fn _put_step {program_len:nat} (program: string program_len, ending: run_end, out: !$B.sized_rope): void =
  case+ ending of
  | Run_succeeded() => ()
  | Run_not_started(_) => let
      val () = $B.sized_rope_bput(out, "check that ")
      val () = $B.sized_rope_bput(out, program)
    in $B.sized_rope_bput(out, " is installed and on PATH") end
  | Run_exited(_) => let
      val () = $B.sized_rope_bput(out, "read ")
      val () = $B.sized_rope_bput(out, program)
    in $B.sized_rope_bput(out, "'s error above and fix what it names") end
  | Run_signaled(_) =>
    $B.sized_rope_bput(out, "run the command again, and look for what killed it (the runner's memory or time limit)")
  | Run_wait_failed(_) =>
    $B.sized_rope_bput(out, "its outcome is not known; run the command again")
  | Run_wait_unexpected(_) =>
    $B.sized_rope_bput(out, "file a bug of the process package with the status")
  | Run_directory_failed(_) =>
    $B.sized_rope_bput(out, "check that the directory is there, relative to the one text-lint runs in")

(* The line that says the end of a run of the program, appended to out: "text-lint: ", what failed,
   ": ", the step to take, and a newline; nothing for a success *)
#pub fn put_run_end {program_len:nat} (program: string program_len, ending: run_end, out: !$B.sized_rope): void

implement put_run_end (program, ending, out) =
  case+ ending of
  | Run_succeeded() => ()
  | _ => let
      val () = $B.sized_rope_bput(out, "text-lint: ")
      val () = _put_what(program, ending, out)
      val () = $B.sized_rope_bput(out, ": ")
      val () = _put_step(program, ending, out)
    in $B.sized_rope_bput(out, "\n") end

(* How a started child ended: its pipes (none is one) closed and the child waited for *)
fn _waited {sin,sout,serr:bool} (started: $P.spawn_pipes(sin, sout, serr)): run_end = let
  val+ ~$P.spawn_pipes_mk(child, input, output, error_end) = started
  val () = $P.pipe_end_close(input)
  val () = $P.pipe_end_close(output)
  val () = $P.pipe_end_close(error_end)
in run_end_of($P.child_wait_outcome(child)) end

(* The program (a name looked up on PATH) run with the arguments (the program's own name is added
   first), its standard input and output this process's and its standard error the stream given
   (the process package's config: inherit, or inherit_fd of an open file), and waited for: how it
   ended *)
#pub fn run_program_with {program_len:nat | program_len <= 4096}
  (program: string program_len, arguments: $L.listv($P.arg_entry), errors: $P.stream_config(false)): run_end

implement run_program_with (program, arguments, errors) = let
  val @(nul | path) = $P.path_of_string_proved(program)
  val @(frozen, view) = $A.barr_freeze(path)
  val spawned = $P.spawn_inherit_env_with_proved(nul | view,
    $L.list_vt_cons(text_argument(program), arguments), $L.list_vt_nil(),
    $P.inherit(), $P.inherit(), errors)
  val () = $A.cborrow_drop(frozen, view)
  val () = $A.barr_free($A.barr_thaw(frozen))
in
  case+ spawned of
  | ~$R.err(errno) => Run_not_started(errno)
  | ~$R.ok(started) => _waited(started)
end

(* run_program_with, its standard error this process's *)
#pub fn run_program {program_len:nat | program_len <= 4096}
  (program: string program_len, arguments: $L.listv($P.arg_entry)): run_end

implement run_program (program, arguments) = run_program_with(program, arguments, $P.inherit())

(* The end of a run of the program: its line (put_run_end) on standard error when it is not a
   success, and whether it is one *)
#pub fn end_succeeded {program_len:nat} (program: string program_len, ending: run_end): bool

implement end_succeeded (program, ending) = let
  val line = $B.sized_rope_create()
  val () = put_run_end(program, ending, line)
  val () = print_rope_to(Standard_error(), line)
in
  case+ ending of
  | Run_succeeded() => true
  | Run_not_started(_) => false
  | Run_exited(_) => false
  | Run_signaled(_) => false
  | Run_wait_failed(_) => false
  | Run_wait_unexpected(_) => false
  | Run_directory_failed(_) => false
end

(* run_program, and its line (put_run_end) on standard error when it did not succeed: whether it
   succeeded *)
#pub fn program_succeeds {program_len:nat | program_len <= 4096}
  (program: string program_len, arguments: $L.listv($P.arg_entry)): bool

implement program_succeeds (program, arguments) = end_succeeded(program, run_program(program, arguments))

(* The directory text[start, stop) and a zero after it, with the proof of the zero, as a spawn in
   a directory takes it *)
fn _directory_path {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n; stop - start < 524288}
  (text: !$A.borrow(byte, l, n), start: int start, stop: int stop)
  : [m:agz][size:pos][cells:$A.cells][k:nat | k < size] ($P.NUL_AT(cells, size, k) | $A.barr(m, size, cells)) = let
  var out : $B.builder(0) = $B.create()
  val () = put_range(text, start, stop, out)
  val () = $B.put_char(out, 0)
  val @(array, used) = $B.into_arr(out)
  val (cells | path) = $A.barr_of_arr(array)
  val (set | path) = $A.barr_set(path, used - 1, 0)
  prval length = $A.setc_len(set, cells)
  prval zero = $A.setc_nth_same(set)
in ($P.NUL_mk(length, zero) | path) end

(* The program (a name looked up on PATH, or a path taken from the directory) run with the
   arguments (the program's own name is added first) in the directory text[start, stop), its
   standard input, output and error /dev/null, and waited for: how it ended *)
#pub fn run_in_directory {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n; stop - start < 524288}
  {program_len:nat | program_len <= 4096}
  (text: !$A.borrow(byte, l, n), start: int start, stop: int stop, program: string program_len,
   arguments: $L.listv($P.arg_entry)): run_end

implement run_in_directory (text, start, stop, program, arguments) = let
  val @(nul | path) = $P.path_of_string_proved(program)
  val @(path_frozen, path_view) = $A.barr_freeze(path)
  val @(directory_nul | directory) = _directory_path(text, start, stop)
  val @(directory_frozen, directory_view) = $A.barr_freeze(directory)
  val spawned = $P.spawn_in_directory_proved(nul, directory_nul | path_view, directory_view,
    $L.list_vt_cons(text_argument(program), arguments), $L.list_vt_nil(),
    $P.dev_null(), $P.dev_null(), $P.dev_null())
  val () = $A.cborrow_drop(path_frozen, path_view)
  val () = $A.barr_free($A.barr_thaw(path_frozen))
  val () = $A.cborrow_drop(directory_frozen, directory_view)
  val () = $A.barr_free($A.barr_thaw(directory_frozen))
in
  case+ spawned of
  | ~$P.spawn_failed(errno) => Run_not_started(errno)
  | ~$P.spawn_directory_failed(errno) => Run_directory_failed(errno)
  | ~$P.spawn_started(started) => _waited(started)
end

(* The diff of the workflow files the pull request changes written to the changes file, from the
   base directory directory[directory_start, directory_stop), the head directory
   head_directory[...], the base commit base[...], the head commit head[...] and the changes file
   changes[...]: whether both runs of git succeeded (program_succeeds says on standard error how one did not, put_run_end's line) *)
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
    program_succeeds("git",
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
