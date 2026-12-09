(* driver -- `repin actions` over a directory (bats-lang/repository-prototype#411).
   Keyword: repin actions.

   The workflow files of a directory (the names ending .yml or .yaml, in the order of
   their names) are read whole, so a file is at most 524288 bytes, and the releases file
   likewise. Every file is first rewritten in memory; only when none has a refused line
   (actions.bats) is any file written, and only a file with a moved pin is, over itself
   (its permission bits stay). The move records of the pins examined, in order, are
   appended to the records the caller prints. The same walk moves the git specs by a heads
   file (`repin git-specs`) and lists their repositories (`repin git-spec-repositories`):
   keyword repin git spec, bats-lang/repository-prototype#982. *)

#include "share/atspre_staload.hats"

#use array as A
#use arith as AR
#use builder as B
#use file as F
#use result as R

staload "actions.sats"
staload "records.sats"
staload "support.sats"

(* The start of line number target (from 1) of text[0, text_len), searching from the
   line that starts at i and is number number *)
fun _line_start {l:agz}{n:pos}{text_len:nat | text_len <= n}{i:nat | i <= text_len} .<text_len - i>.
  (text: !$A.borrow(byte, l, n), text_len: int text_len, i: int i, number: int, target: int)
  : [k:nat | k <= text_len] int k =
  if number >= target then i
  else let
    val stop = find_byte(text, text_len, i, 10)
  in
    if stop >= text_len then i else _line_start(text, text_len, stop + 1, number + 1, target)
  end

(* What a walk over the workflow files does: move the action pins by the releases at the time now,
   move the git specs by the heads (keyword: repin git spec), or list the repositories of the
   git specs. Every caller matches all three (case+). *)
datatype walk_job =
  | Job_actions
  | Job_git_specs
  | Job_git_spec_repositories

(* The refusal (its words, which the job chose) appended to errors: the file, the line number and the line *)
fn _say_refused {path_loc:agz}{path_size:pos}{path_len:nat | path_len <= path_size}
  {text_loc:agz}{text_size:pos}{text_len:nat | text_len <= text_size}
  (path: !$A.borrow(byte, path_loc, path_size), path_len: int path_len,
   text: !$A.borrow(byte, text_loc, text_size), text_len: int text_len, number: int,
   refusal: string, errors: !$B.sized_rope): void = let
  val start = _line_start(text, text_len, 0, 1, number)
  val stop = find_byte(text, text_len, start, 10)
  val () = $B.sized_rope_bput(errors, g1ofg0(refusal))
  val () = $B.sized_rope_copy(errors, path, 0, path_len)
  val () = $B.sized_rope_bput(errors, ":")
  val () = put_age(errors, number)
  val () = $B.sized_rope_bput(errors, ": ")
  val () = $B.sized_rope_copy(errors, text, start, stop)
  val () = $B.sized_rope_bput(errors, "\n")
in () end

(* One file: its text rewritten in memory (records appended to records); a refused line
   leaves the file alone. When write is true a file with a moved pin is written over
   itself. 0 when it went well, else 1 (said on standard error). *)
fn _process_file {path_loc:agz}{path_size:pos}
  {path_len:nat | path_len <= path_size; path_len < 524288}
  {releases_loc:agz}{releases_size:pos | releases_size <= 524288}
  {releases_len:nat | releases_len <= releases_size}
  (path: !$A.borrow(byte, path_loc, path_size), path_len: int path_len,
   releases: !$A.borrow(byte, releases_loc, releases_size), releases_len: int releases_len,
   now: lint, job: walk_job, write: bool, records: !$B.sized_rope, errors: !$B.sized_rope)
  : int = let
  var text : $B.builder(0) = $B.create()
  val @(ended, words) = read_file(path, path_len, text)
  val @(text_array, text_len) = $B.to_arr(text)
  val @(text_frozen, text_view) = $A.freeze<byte>(text_array)
  val status =
    (case+ ended of
     | Read_failed() => let
         val () = $B.sized_rope_bput(errors, "repin: cannot read ")
         val () = $B.sized_rope_copy(errors, path, 0, path_len)
         val () = $B.sized_rope_bput(errors, ": ")
         val () = $B.sized_rope_bput(errors, g1ofg0(words))
         val () = $B.sized_rope_bput(errors, "\n")
       in 1 end
     | Read_too_long() => let
         val () = $B.sized_rope_bput(errors, "repin: over 524288 bytes: ")
         val () = $B.sized_rope_copy(errors, path, 0, path_len)
         val () = $B.sized_rope_bput(errors, "\n")
       in 1 end
     | Read_whole() => let
         val out = $B.sized_rope_create()
         val @(bad, changed, refusal) =
           (case+ job of
            | Job_actions() => let
                val @(bad, changed) =
                  rewrite_actions(text_view, text_len, releases, releases_len, now, out, records)
              in @(bad, changed, "repin: refused, not a plain uses line of a pin: ") end
            | Job_git_specs() => let
                val @(bad, changed) =
                  rewrite_git_specs(text_view, text_len, releases, releases_len, out, records)
              in @(bad, changed, "repin: no head for the repository of this git spec (give it a line of HEADS): ") end
            | Job_git_spec_repositories() => let
                val () = git_spec_repositories(text_view, text_len, records)
              in @(0, false, "") end): @(int, bool, string)
       in
         if bad > 0 then let
           val () = _say_refused(path, path_len, text_view, text_len, bad, refusal, errors)
           val () = discard_rope(out)
         in 1 end
         else if write && changed then
           (if write_rope_file(path, path_len, out) then 0
            else let
              val () = $B.sized_rope_bput(errors, "repin: cannot write ")
              val () = $B.sized_rope_copy(errors, path, 0, path_len)
              val () = $B.sized_rope_bput(errors, "\n")
            in 1 end)
         else let val () = discard_rope(out) in 0 end
       end): int
  val () = $A.drop<byte>(text_frozen, text_view)
  val () = $A.free<byte>($A.thaw<byte>(text_frozen))
in status end

(* The entry i of the directory dir[0, dir_len), when its name ends .yml or .yaml: how
   many files did not go well *)
fn _process_entry {entry_count:nat}{i:nat | i < entry_count}
  {dir_loc:agz}{dir_size:pos}{dir_len:nat | dir_len <= dir_size; dir_len <= 4096}
  {releases_loc:agz}{releases_size:pos | releases_size <= 524288}
  {releases_len:nat | releases_len <= releases_size}
  (entries: !$F.entries(entry_count), i: int i,
   dir: !$A.borrow(byte, dir_loc, dir_size), dir_len: int dir_len,
   releases: !$A.borrow(byte, releases_loc, releases_size), releases_len: int releases_len,
   now: lint, job: walk_job, write: bool, records: !$B.sized_rope, errors: !$B.sized_rope)
  : int = let
  val name_buffer = $A.alloc<byte>(1024)
  val name_len = $F.entries_name(entries, i, name_buffer, 1024)
  val @(name_frozen, name_view) = $A.freeze<byte>(name_buffer)
  val workflow =
    (if name_len >= 5 && span_is(name_view, name_len - 5, name_len, ".yaml") then true
     else if name_len >= 4 then span_is(name_view, name_len - 4, name_len, ".yml")
     else false): bool
  val status =
    (if ~workflow then 0
     else let
       var path : $B.builder(0) = $B.create()
       val () = put_range(dir, 0, dir_len, path)
       val () = $B.put_char(path, $AR.low_byte(47))
       val () = put_range(name_view, 0, name_len, path)
       val @(path_array, path_len) = $B.to_arr(path)
       val @(path_frozen, path_view) = $A.freeze<byte>(path_array)
       val status =
         _process_file(path_view, path_len, releases, releases_len, now, job, write, records, errors)
       val () = $A.drop<byte>(path_frozen, path_view)
       val () = $A.free<byte>($A.thaw<byte>(path_frozen))
     in status end): int
  val () = $A.drop<byte>(name_frozen, name_view)
  val () = $A.free<byte>($A.thaw<byte>(name_frozen))
in status end

fun _each_entry {entry_count:nat}{i:nat | i <= entry_count}
  {dir_loc:agz}{dir_size:pos}{dir_len:nat | dir_len <= dir_size; dir_len <= 4096}
  {releases_loc:agz}{releases_size:pos | releases_size <= 524288}
  {releases_len:nat | releases_len <= releases_size} .<entry_count - i>.
  (entries: !$F.entries(entry_count), entry_count: int entry_count, i: int i,
   dir: !$A.borrow(byte, dir_loc, dir_size), dir_len: int dir_len,
   releases: !$A.borrow(byte, releases_loc, releases_size), releases_len: int releases_len,
   now: lint, job: walk_job, write: bool, records: !$B.sized_rope, errors: !$B.sized_rope)
  : int =
  if i >= entry_count then 0
  else let
    val failed =
      _process_entry(entries, i, dir, dir_len, releases, releases_len, now, job, write, records, errors)
    val rest = _each_entry(entries, entry_count, i + 1, dir, dir_len, releases, releases_len,
      now, job, write, records, errors)
  in failed + rest end

(* The writing pass, unless the first failed: how many files did not go well *)
fn _write_pass {entry_count:nat}
  {dir_loc:agz}{dir_size:pos}{dir_len:nat | dir_len <= dir_size; dir_len <= 4096}
  {releases_loc:agz}{releases_size:pos | releases_size <= 524288}
  {releases_len:nat | releases_len <= releases_size}
  (first: int, entries: !$F.entries(entry_count), entry_count: int entry_count,
   dir: !$A.borrow(byte, dir_loc, dir_size), dir_len: int dir_len,
   releases: !$A.borrow(byte, releases_loc, releases_size), releases_len: int releases_len,
   now: lint, job: walk_job, records: !$B.sized_rope, errors: !$B.sized_rope)
  : int =
  if first > 0 then 1
  else _each_entry(entries, entry_count, 0, dir, dir_len, releases, releases_len, now, job, true,
    records, errors)

(* Both passes over the entries of the directory: whether every file went well *)
fn _rewrite_directory {dir_loc:agz}{dir_size:pos}
  {dir_len:nat | dir_len <= dir_size; dir_len <= 4096}
  {releases_loc:agz}{releases_size:pos | releases_size <= 524288}
  {releases_len:nat | releases_len <= releases_size}
  (dir: !$A.borrow(byte, dir_loc, dir_size), dir_len: int dir_len,
   releases: !$A.borrow(byte, releases_loc, releases_size), releases_len: int releases_len,
   now: lint, job: walk_job, records: !$B.sized_rope, errors: !$B.sized_rope)
  : int =
  case+ list_directory(dir, dir_len) of
  | ~$R.err(failure) => let
      val () = $B.sized_rope_bput(errors, "repin: cannot read the workflow directory: ")
      val () = $B.sized_rope_bput(errors, g1ofg0($F.io_error_text(failure)))
      val () = $B.sized_rope_bput(errors, "\n")
    in 1 end
  | ~$R.ok(entries) => let
      val count = $F.entries_count(entries)
      val scratch = $B.sized_rope_create()
      val first = _each_entry(entries, count, 0, dir, dir_len, releases, releases_len, now, job,
        false, scratch, errors)
      val () = discard_rope(scratch)
      val second = _write_pass(first, entries, count, dir, dir_len, releases, releases_len,
        now, job, records, errors)
      val () = $F.entries_free(entries)
    in if second > 0 then 1 else 0 end

(* Rewrites the action pins of the workflow files of the directory args[dir_start,
   dir_stop) by the releases file args[releases_start, releases_stop) at the time now (whole
   seconds): 0 when it went well, with the move records appended to records, else 1 (said on
   standard error) with no file written when a file has a refused line or the releases file
   is not release lines. *)
#pub fn run_actions {args_loc:agz}{args_size:pos}{dir_stop:nat | dir_stop <= args_size}
  {dir_start:nat | dir_start <= dir_stop; dir_stop - dir_start <= 4096}
  {releases_stop:nat | releases_stop <= args_size}
  {releases_start:nat | releases_start <= releases_stop; releases_stop - releases_start <= 4096}
  (args: !$A.borrow(byte, args_loc, args_size), dir_start: int dir_start, dir_stop: int dir_stop,
   releases_start: int releases_start, releases_stop: int releases_stop, now: lint,
   records: !$B.sized_rope, errors: !$B.sized_rope): int

implement run_actions (args, dir_start, dir_stop, releases_start, releases_stop, now, records, errors) = let
  var dir_builder : $B.builder(0) = $B.create()
  val () = put_range(args, dir_start, dir_stop, dir_builder)
  val @(dir_array, dir_len) = $B.to_arr(dir_builder)
  val @(dir_frozen, dir_view) = $A.freeze<byte>(dir_array)
  var releases_path : $B.builder(0) = $B.create()
  val () = put_range(args, releases_start, releases_stop, releases_path)
  val @(path_array, path_len) = $B.to_arr(releases_path)
  val @(path_frozen, path_view) = $A.freeze<byte>(path_array)
  var releases_builder : $B.builder(0) = $B.create()
  val @(ended, words) = read_file(path_view, path_len, releases_builder)
  val @(releases_array, releases_len) = $B.to_arr(releases_builder)
  val @(releases_frozen, releases_view) = $A.freeze<byte>(releases_array)
  val status =
    (case+ ended of
     | Read_failed() => let
         val () = $B.sized_rope_bput(errors, "repin: cannot read the releases: ")
         val () = $B.sized_rope_bput(errors, g1ofg0(words))
         val () = $B.sized_rope_bput(errors, "\n")
       in 1 end
     | Read_too_long() => let
         val () = $B.sized_rope_bput(errors, "repin: the releases file is over 524288 bytes\n")
       in 1 end
     | Read_whole() => let
         val bad = validate_releases(releases_view, releases_len)
       in
         if bad > 0 then let
           val () = $B.sized_rope_bput(errors, "repin: line ")
           val () = put_age(errors, bad)
           val () = $B.sized_rope_bput(errors, " of the releases is not a release\n")
         in 1 end
         else _rewrite_directory(dir_view, dir_len, releases_view, releases_len, now, Job_actions(), records, errors)
       end): int
  val () = $A.drop<byte>(releases_frozen, releases_view)
  val () = $A.free<byte>($A.thaw<byte>(releases_frozen))
  val () = $A.drop<byte>(path_frozen, path_view)
  val () = $A.free<byte>($A.thaw<byte>(path_frozen))
  val () = $A.drop<byte>(dir_frozen, dir_view)
  val () = $A.free<byte>($A.thaw<byte>(dir_frozen))
in status end

(* Moves the git specs of the workflow files of the directory args[dir_start, dir_stop) to the
   commits of the heads file args[heads_start, heads_stop) (keyword: repin git spec, #982): 0
   when it went well, with each move appended to moves, else 1 (said on standard error) with no
   file written when a spec's repository has no head or the heads file is not head lines. *)
#pub fn run_git_specs {args_loc:agz}{args_size:pos}{dir_stop:nat | dir_stop <= args_size}
  {dir_start:nat | dir_start <= dir_stop; dir_stop - dir_start <= 4096}
  {heads_stop:nat | heads_stop <= args_size}
  {heads_start:nat | heads_start <= heads_stop; heads_stop - heads_start <= 4096}
  (args: !$A.borrow(byte, args_loc, args_size), dir_start: int dir_start, dir_stop: int dir_stop,
   heads_start: int heads_start, heads_stop: int heads_stop, moves: !$B.sized_rope, errors: !$B.sized_rope): int

implement run_git_specs (args, dir_start, dir_stop, heads_start, heads_stop, moves, errors) = let
  var dir_builder : $B.builder(0) = $B.create()
  val () = put_range(args, dir_start, dir_stop, dir_builder)
  val @(dir_array, dir_len) = $B.to_arr(dir_builder)
  val @(dir_frozen, dir_view) = $A.freeze<byte>(dir_array)
  var heads_path : $B.builder(0) = $B.create()
  val () = put_range(args, heads_start, heads_stop, heads_path)
  val @(path_array, path_len) = $B.to_arr(heads_path)
  val @(path_frozen, path_view) = $A.freeze<byte>(path_array)
  var heads_builder : $B.builder(0) = $B.create()
  val @(ended, words) = read_file(path_view, path_len, heads_builder)
  val @(heads_array, heads_len) = $B.to_arr(heads_builder)
  val @(heads_frozen, heads_view) = $A.freeze<byte>(heads_array)
  val status =
    (case+ ended of
     | Read_failed() => let
         val () = $B.sized_rope_bput(errors, "repin: cannot read the heads: ")
         val () = $B.sized_rope_bput(errors, g1ofg0(words))
         val () = $B.sized_rope_bput(errors, "\n")
       in 1 end
     | Read_too_long() => let
         val () = $B.sized_rope_bput(errors, "repin: the heads file is over 524288 bytes\n")
       in 1 end
     | Read_whole() => let
         val bad = validate_heads(heads_view, heads_len)
       in
         if bad > 0 then let
           val () = $B.sized_rope_bput(errors, "repin: line ")
           val () = put_age(errors, bad)
           val () = $B.sized_rope_bput(errors, " of the heads is not `<owner>/<repo> <40 hex>`\n")
         in 1 end
         else _rewrite_directory(dir_view, dir_len, heads_view, heads_len, 0L, Job_git_specs(), moves, errors)
       end): int
  val () = $A.drop<byte>(heads_frozen, heads_view)
  val () = $A.free<byte>($A.thaw<byte>(heads_frozen))
  val () = $A.drop<byte>(path_frozen, path_view)
  val () = $A.free<byte>($A.thaw<byte>(path_frozen))
  val () = $A.drop<byte>(dir_frozen, dir_view)
  val () = $A.free<byte>($A.thaw<byte>(dir_frozen))
in status end

(* The `<owner>/<repo>` of each git spec of the workflow files of the directory args[dir_start,
   dir_stop), a line each, appended to out: 0, else 1 (said on standard error) *)
#pub fn run_git_spec_repositories {args_loc:agz}{args_size:pos}{dir_stop:nat | dir_stop <= args_size}
  {dir_start:nat | dir_start <= dir_stop; dir_stop - dir_start <= 4096}
  (args: !$A.borrow(byte, args_loc, args_size), dir_start: int dir_start, dir_stop: int dir_stop,
   out: !$B.sized_rope, errors: !$B.sized_rope): int

implement run_git_spec_repositories (args, dir_start, dir_stop, out, errors) = let
  var dir_builder : $B.builder(0) = $B.create()
  val () = put_range(args, dir_start, dir_stop, dir_builder)
  val @(dir_array, dir_len) = $B.to_arr(dir_builder)
  val @(dir_frozen, dir_view) = $A.freeze<byte>(dir_array)
  var none : $B.builder(0) = $B.create()
  val () = $B.bput(none, "-")
  val @(none_array, none_len) = $B.to_arr(none)
  val @(none_frozen, none_view) = $A.freeze<byte>(none_array)
  val status = _rewrite_directory(dir_view, dir_len, none_view, 0, 0L, Job_git_spec_repositories(), out, errors)
  val () = $A.drop<byte>(none_frozen, none_view)
  val () = $A.free<byte>($A.thaw<byte>(none_frozen))
  val () = $A.drop<byte>(dir_frozen, dir_view)
  val () = $A.free<byte>($A.thaw<byte>(dir_frozen))
in status end
