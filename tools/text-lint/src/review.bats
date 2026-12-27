(* review -- the checks of the bats source a change adds, for a pull request before a reviewer
   reads it (bats-lang/repository-prototype#940). Keyword: text-lint review.

   The changes are a diff without context (git diff -U0), its paths relative to the directory
   text-lint runs in. A file of it is judged when it is a .bats file under a src/ directory and
   no directory before that src/ is a tests/ (a test's fixture is wrong on purpose); its package
   is the directory that holds that src/. Only what the change adds is judged: an arm, a
   definition or a match is the change's when one of its lines is an added line of the diff.

   reporting (check 2: failure reporting is one function built from data):
   * an added arm _ (or a lowercase name alone) of a match of constructors (source.bats), so an
     outcome added later is handled without being named;
   * an added case or case- that opens a match of constructors: ATS2 reports a match it leaves
     incomplete only as a warning, case+ as an error;
   * an added definition (source.bats) that is a copy of another definition of its package (the
     .bats files of its src/ and src/bin/, a _tests.bats module aside): the same tokens, names
     and constants aside.

   mutants (check 1: every outcome's handling is needed by a test): every added arm of a match of
   constructors, outside a _tests.bats module, a test block and a proof, is changed, and the
   package's steps are run again in its directory with the repository given: bats check, bats
   build (a package with a src/bin/: bats build refuses a library, whose C bats test builds),
   bats test (first with --filter, below), then tests/static/run.sh (or bats fixtures tests/static
   when tests/static has no run.sh, as package-check.yml, #1042) and tests/dynamic/run.sh when they
   are there. The change
   is the arm's words (the first letter of each string literal of its body in the other case)
   when it has a string, else a stop (exit 97 before its body). A change that fails at check or
   build never built; one that fails a later step is caught; one that passes them all is a
   finding. The steps are run first with no change and must pass; the file is put back after
   each change.

   Each run of a step is stopped after STEP_SECONDS (#949, coreutils' timeout): a run that was
   stopped is neither passed nor caught but a finding of its own (Mutant_timed_out with its step,
   Package_timed_out for the package with no change). Of bats test, the tests whose names hold the
   name of the definition the arm is in are run first (bats test --filter): when one fails the arm
   is caught, and when they pass, or none is named so, all the tests are run as before.

   Every finding is one line, made by put_finding from the finding's data: where, what, and the
   step to take, from one total match. *)

#include "share/atspre_staload.hats"

#use array as A
#use arith as AR
#use builder as B
#use file as F
#use list as L
#use process as P
#use result as R

staload "changes.sats"
staload "source.sats"
staload "support.sats"

(* ============================================================
   The diff
   ============================================================ *)

(* The start of the line after the one that starts at i, else limit *)
fn _next_line {l:agz}{n:pos}{limit:nat | limit <= n}{i:nat | i < limit}
  (diff: !$A.borrow(byte, l, n), limit: int limit, i: int i): [j:nat | i < j; j <= limit] int j = let
  val stop = find_byte(diff, limit, i, 10)
in
  if stop >= limit then limit else stop + 1
end

(* The start of the first line at or after i that starts a file of the diff, else limit *)
fun _file_start {l:agz}{n:pos}{limit:nat | limit <= n}{i:nat | i <= limit} .<limit - i>.
  (diff: !$A.borrow(byte, l, n), limit: int limit, i: int i): [j:nat | i <= j; j <= limit] int j =
  if i >= limit then limit
  else if starts_with(diff, limit, i, "diff --git ") then i
  else _file_start(diff, limit, _next_line(diff, limit, i))

(* The path of the file of the diff whose lines are diff[i, stop): after "+++ b/" up to the end of
   its line; an empty span (at stop) when the file has none (it was deleted) *)
fun _path_span {l:agz}{n:pos}{stop:nat | stop <= n}{i:nat | i <= stop} .<stop - i>.
  (diff: !$A.borrow(byte, l, n), stop: int stop, i: int i)
  : [path_start,path_stop:nat | i <= path_start; path_start <= path_stop; path_stop <= stop]
    @(int path_start, int path_stop) =
  if i >= stop then @(stop, stop)
  else if starts_with(diff, stop, i, "@@") then @(stop, stop)
  else if starts_with(diff, stop, i, "+++ b/") then
    (if i + 6 <= stop then let val path_stop = find_byte(diff, stop, i + 6, 10) in @(i + 6, path_stop) end
     else @(stop, stop))
  else _path_span(diff, stop, _next_line(diff, stop, i))

(* The digits at diff[i, limit) read as a number, and where they stop *)
fun _number {l:agz}{n:pos}{limit:nat | limit <= n}{i:nat | i <= limit} .<limit - i>.
  (diff: !$A.borrow(byte, l, n), limit: int limit, i: int i, value: int)
  : [j:nat | i <= j; j <= limit] @(int, int j) =
  if i >= limit then @(value, limit)
  else let
    val c = byte2int0($A.read<byte>(diff, i))
  in
    if c >= 48 && c <= 57 then _number(diff, limit, i + 1, value * 10 + (c - 48))
    else @(value, i)
  end

(* Whether the hunk header "@@ -a,b +c,d @@" at diff[i, stop) adds a line in [first, last]: the
   lines c to c + d - 1 (d is 1 when it is not written) *)
fn _hunk_touches {l:agz}{n:pos}{stop:nat | stop <= n}{i:nat | i <= stop}
  (diff: !$A.borrow(byte, l, n), stop: int stop, i: int i, first: int, last: int): bool = let
  val plus = find_byte(diff, stop, i, 43)
in
  if plus >= stop then false
  else let
    val @(added_first, after) = _number(diff, stop, plus + 1, 0)
    val @(count, _) =
      (if after < stop then
         (if byte2int0($A.read<byte>(diff, after)) = 44 then _number(diff, stop, after + 1, 0)
          else @(1, after))
       else @(1, after)): [j:nat] @(int, int j)
  in count > 0 && added_first <= last && added_first + count - 1 >= first end
end

(* Whether a hunk of the file whose lines are diff[i, stop) adds a line in [first, last] *)
fun _lines_added {l:agz}{n:pos}{stop:nat | stop <= n}{i:nat | i <= stop} .<stop - i>.
  (diff: !$A.borrow(byte, l, n), stop: int stop, i: int i, first: int, last: int): bool =
  if i >= stop then false
  else let
    val line_stop = find_byte(diff, stop, i, 10)
  in
    if starts_with(diff, stop, i, "@@ ") && _hunk_touches(diff, line_stop, i, first, last) then true
    else if line_stop >= stop then false
    else _lines_added(diff, stop, line_stop + 1, first, last)
  end

(* ============================================================
   The paths
   ============================================================ *)

(* Whether path[start, stop) ends with the text ending *)
fn _ends_with {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}{ending_len:nat}
  (path: !$A.borrow(byte, l, n), start: int start, stop: int stop, ending: string ending_len): bool = let
  val ending_len = g1u2i(string1_length(ending))
in
  if stop - start < ending_len then false
  else span_is(path, stop - ending_len, stop, ending)
end

(* The components of path[i, stop) read from one that starts at i: where the first src/ one
   starts (stop when there is none), and whether a tests/ one comes before it *)
fun _source_start {l:agz}{n:pos}{stop:nat | stop <= n}{i:nat | i <= stop} .<stop - i>.
  (path: !$A.borrow(byte, l, n), stop: int stop, i: int i, tests: bool)
  : [j:nat | i <= j; j <= stop] @(int j, bool) =
  if i >= stop then @(stop, tests)
  else if starts_with(path, stop, i, "src/") then @(i, tests)
  else let
    val slash = find_byte(path, stop, i, 47)
  in
    if slash >= stop then @(stop, tests)
    else _source_start(path, stop, slash + 1, tests || starts_with(path, stop, i, "tests/"))
  end

(* Whether path[start, stop) is judged: a .bats file under a src/ before which no directory is a
   tests/ *)
#pub fn is_source_path {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (path: !$A.borrow(byte, l, n), start: int start, stop: int stop): bool

implement is_source_path (path, start, stop) = let
  val @(source, tests) = _source_start(path, stop, start, false)
in
  _ends_with(path, start, stop, ".bats") && source < stop && ~tests
end

(* Whether path[start, stop) is a test module, which copies and mutants leave alone *)
fn _is_test_module {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (path: !$A.borrow(byte, l, n), start: int start, stop: int stop): bool =
  _ends_with(path, start, stop, "_tests.bats")

(* The package directory of path[start, stop), the part before its src/, written to out: "." when
   that part is empty *)
fn _put_package {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n; stop - start <= 4096}
  (path: !$A.borrow(byte, l, n), start: int start, stop: int stop,
   out: !$B.builder(0) >> [k:nat | k <= 4096] $B.builder(k)): void = let
  val @(source, _) = _source_start(path, stop, start, false)
in
  if source <= start then $B.bput(out, ".")
  else put_range(path, start, source - 1, out)
end

(* ============================================================
   The findings
   ============================================================ *)

(* How an arm was changed *)
#pub datatype mutant_kind =
  | Words_mutant
  | Stop_mutant

(* A command of a package's tests, which a finding of tests that fail with no change names *)
#pub datatype tests_command =
  | Tests_unit
  | Tests_static_script
  | Tests_static_fixtures
  | Tests_dynamic_script

(* A finding of a check: at a line of the file it is about, or about the file or the package *)
#pub datavtype finding =
  | Default_arm of (int)
  | Plain_case of (int)
  | {l:agz}{k:nat | k <= $B.BUILDER_CAP}
    Copied_definition of (int, $A.arr(byte, l, $B.BUILDER_CAP), int k, int)
  | Mutant_survived of (int, mutant_kind)
  | Mutant_never_built of (int, mutant_kind)
  | Mutant_timed_out of (int, mutant_kind, int, int)
  | Package_timed_out of (int, int)
  | Package_not_built of ()
  | Package_tests_fail of (tests_command)
  | File_too_long of ()
  | File_not_read of ()
  | Directory_not_listed of ()
  | Mutant_not_written of ()
  | File_not_restored of ()
  | Path_too_long of ()

(* The step of a package's run (_step), in words *)
#pub fn put_step_name (out: !$B.sized_rope, step: int): void

implement put_step_name (out, step) =
  if step = 0 then $B.sized_rope_bput(out, "bats check")
  else if step = 1 then $B.sized_rope_bput(out, "bats build")
  else if step = 2 then $B.sized_rope_bput(out, "bats test --filter")
  else if step = 3 then $B.sized_rope_bput(out, "bats test")
  else if step = 4 then $B.sized_rope_bput(out, "tests/static/run.sh")
  else if step = 5 then $B.sized_rope_bput(out, "bats fixtures tests/static")
  else $B.sized_rope_bput(out, "tests/dynamic/run.sh")

(* ":<line>: " *)
fn _put_line (out: !$B.sized_rope, line: int): void = let
  val () = $B.sized_rope_bput(out, ":")
  val () = put_number(out, line)
in $B.sized_rope_bput(out, ": ") end

(* How the arm was changed, in words *)
#pub fn put_mutant_kind (out: !$B.sized_rope, kind: mutant_kind): void

implement put_mutant_kind (out, kind) =
  case+ kind of
  | Words_mutant() => $B.sized_rope_bput(out, "its words changed (a letter of each string in the other case)")
  | Stop_mutant() => $B.sized_rope_bput(out, "replaced by a stop (exit 97)")

(* The command, as the package's directory runs it *)
#pub fn put_tests_command (out: !$B.sized_rope, command: tests_command): void

implement put_tests_command (out, command) =
  case+ command of
  | Tests_unit() => $B.sized_rope_bput(out, "bats test")
  | Tests_static_script() => $B.sized_rope_bput(out, "tests/static/run.sh")
  | Tests_static_fixtures() => $B.sized_rope_bput(out, "bats fixtures tests/static")
  | Tests_dynamic_script() => $B.sized_rope_bput(out, "tests/dynamic/run.sh")

(* The line of a finding about the file or directory place[start, stop), appended to out: the
   place, the line when there is one, what, the step to take, and a newline; the finding is
   consumed *)
#pub fn put_finding {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (out: !$B.sized_rope, place: !$A.borrow(byte, l, n), start: int start, stop: int stop,
   finding: finding): void

implement put_finding (out, place, start, stop, finding) = let
  val () = $B.sized_rope_copy(out, place, start, stop)
  val () =
    (case+ finding of
     | ~Default_arm(line) => let
         val () = _put_line(out, line)
       in $B.sized_rope_bput(out, "a match of constructors has a default arm (_ or a name alone), so a constructor added later is handled without being named: match each constructor by name") end
     | ~Plain_case(line) => let
         val () = _put_line(out, line)
       in $B.sized_rope_bput(out, "a match of constructors opens with case or case-, which leaves a constructor out with only a warning: write case+") end
     | ~Copied_definition(line, other, other_len, other_line) => let
         val () = _put_line(out, line)
         val () = $B.sized_rope_bput(out, "a copy of the definition at ")
         val @(frozen, view) = $A.freeze<byte>(other)
         val () = $B.sized_rope_copy(out, view, 0, other_len)
         val () = $A.drop<byte>(frozen, view)
         val () = $A.free<byte>($A.thaw<byte>(frozen))
         val () = _put_line(out, other_line)
       in $B.sized_rope_bput(out, "the same tokens, names and constants aside: make one function of the two, with what differs as a parameter") end
     | ~Mutant_survived(line, kind) => let
         val () = _put_line(out, line)
         val () = $B.sized_rope_bput(out, "the tests pass with this arm's handling ")
         val () = put_mutant_kind(out, kind)
       in $B.sized_rope_bput(out, ": add a test that fails without this arm's handling") end
     | ~Mutant_never_built(line, kind) => let
         val () = _put_line(out, line)
         val () = $B.sized_rope_bput(out, "the package does not build with this arm's handling ")
         val () = put_mutant_kind(out, kind)
       in $B.sized_rope_bput(out, ": move the arm's handling to a function it calls, which a stop can replace") end
     | ~Mutant_timed_out(line, kind, step, seconds) => let
         val () = _put_line(out, line)
         val () = $B.sized_rope_bput(out, "the run of ")
         val () = put_step_name(out, step)
         val () = $B.sized_rope_bput(out, " with this arm's handling ")
         val () = put_mutant_kind(out, kind)
         val () = $B.sized_rope_bput(out, " did not end in ")
         val () = put_number(out, seconds)
       in $B.sized_rope_bput(out, " seconds, so it was stopped and the arm is not counted as caught: find what the arm's handling makes it wait for and make the test end without it") end
     | ~Package_timed_out(step, seconds) => let
         val () = $B.sized_rope_bput(out, ": the run of ")
         val () = put_step_name(out, step)
         val () = $B.sized_rope_bput(out, " with no change did not end in ")
         val () = put_number(out, seconds)
       in $B.sized_rope_bput(out, " seconds, so it was stopped: run it in the package and fix what makes it wait") end
     | ~Package_not_built() =>
       $B.sized_rope_bput(out, ": the package does not build with no change: run bats check and bats build in it and fix what they say")
     | ~Package_tests_fail(command) => let
         val () = $B.sized_rope_bput(out, ": the package's tests fail with no change: ")
         val () = put_tests_command(out, command)
       in $B.sized_rope_bput(out, " fails in it: run it there and fix what it says first") end
     | ~File_too_long() =>
       $B.sized_rope_bput(out, ": the file is longer than text-lint reads (524288 bytes): split it into modules")
     | ~File_not_read() =>
       $B.sized_rope_bput(out, ": the file cannot be read: check that it is there and readable from the directory text-lint runs in, where the paths of the changes start")
     | ~Directory_not_listed() =>
       $B.sized_rope_bput(out, ": the directory cannot be listed: check that it is a directory and readable")
     | ~Mutant_not_written() =>
       $B.sized_rope_bput(out, ": a change could not be written over the file: make the file writable and run the check again")
     | ~File_not_restored() =>
       $B.sized_rope_bput(out, ": the file could not be put back after a change, so it holds the change now: put it back with git checkout before anything else")
     | ~Path_too_long() =>
       $B.sized_rope_bput(out, ": the path (its first 64 bytes here) is longer than text-lint reads (4096 bytes): shorten it")): void
in $B.sized_rope_bput(out, "\n") end

(* ============================================================
   Reading
   ============================================================ *)

(* The file at the path bytes[start, stop) read whole: whether it was, the text as an array of the
   builder's size and its length, and the findings of a read that was not whole (about the
   path), appended to out *)
fn _read_or_finding {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n; stop - start < 524288}
  (out: !$B.sized_rope, bytes: !$A.borrow(byte, l, n), start: int start, stop: int stop)
  : @(bool, [m:agz] $A.arr(byte, m, $B.BUILDER_CAP), [k:nat | k <= $B.BUILDER_CAP] int k, int) = let
  var path : $B.builder(0) = $B.create()
  val () = put_range(bytes, start, stop, path)
  val @(path_array, path_len) = $B.to_arr(path)
  val @(path_frozen, path_view) = $A.freeze<byte>(path_array)
  var text : $B.builder(0) = $B.create()
  val @(ended, _) = read_file(path_view, path_len, text)
  val () = $A.drop<byte>(path_frozen, path_view)
  val () = $A.free<byte>($A.thaw<byte>(path_frozen))
  val @(array, used) = $B.to_arr(text)
in
  case+ ended of
  | Read_whole() => @(true, array, used, 0)
  | Read_too_long() => let
      val () = put_finding(out, bytes, start, stop, File_too_long())
    in @(false, array, used, 1) end
  | Read_failed() => let
      val () = put_finding(out, bytes, start, stop, File_not_read())
    in @(false, array, used, 1) end
end

(* ============================================================
   reporting: the matches
   ============================================================ *)

(* Whether the arm whose | stops at i is a default one: its pattern is _ or a lowercase name
   alone, before its => *)
fn _is_default_arm {l:agz}{n:pos}{len:nat | len <= n}{i:nat | i <= len}
  (text: !$A.borrow(byte, l, n), len: int len, i: int i): bool = let
  val @(start, stop) = next_token(text, len, i)
  val @(arrow_start, arrow_stop) = next_token(text, len, stop)
in
  if ~span_is(text, arrow_start, arrow_stop, "=>") then false
  else if span_is(text, start, stop, "_") then true
  else if span_is(text, start, stop, "true") || span_is(text, start, stop, "false") then false
  else if start >= stop then false
  else let
    val first = byte2int0($A.read<byte>(text, start))
  in is_name(text, start, stop) && first >= 97 && first <= 122 end
end

(* The matches of constructors that the hunks of diff[section_start, section_stop) add to, in
   text[i, len): a default arm or a case or case- that opens one, a finding each about the path
   diff[path_start, path_stop), appended to out: found and how many more. A tail call for each
   token, so the stack does not grow with the file (keyword: text-lint tail calls, #1213) *)
fun _matches {dl,tl:agz}{dn,tn:pos}{section_stop:nat | section_stop <= dn}
  {section_start:nat | section_start <= section_stop}
  {path_start,path_stop:nat | path_start <= path_stop; path_stop <= dn}{len:nat | len <= tn}
  {i:nat | i <= len} .<len - i>.
  (diff: !$A.borrow(byte, dl, dn), section_start: int section_start, section_stop: int section_stop,
   path_start: int path_start, path_stop: int path_stop, text: !$A.borrow(byte, tl, tn), len: int len,
   i: int i, out: !$B.sized_rope, found: int): int = let
  val @(start, stop) = next_token(text, len, i)
in
  if stop >= len then found
  else let
    val default_arm = span_is(text, start, stop, "|") && _is_default_arm(text, len, stop)
    val plain_case = span_is(text, start, stop, "case") || span_is(text, start, stop, "case-")
    val line = (if default_arm || plain_case then line_of(text, start) else 0): int
    val here =
      (if ~(default_arm || plain_case) then 0
       else if ~_lines_added(diff, section_stop, section_start, line, line) then 0
       else if plain_case then
         (if has_constructor_arm(text, len, stop) then let
            val () = put_finding(out, diff, path_start, path_stop, Plain_case(line))
          in 1 end
          else 0)
       else let
         val owner = owner_of(text, len, start)
       in
         if owner < 0 then 0
         else if owner >= start then 0
         else let
           val @(_, owner_stop) = next_token(text, start, owner)
         in
           if has_constructor_arm(text, start, owner_stop) then let
             val () = put_finding(out, diff, path_start, path_stop, Default_arm(line))
           in 1 end
           else 0
         end
       end): int
  in _matches(diff, section_start, section_stop, path_start, path_stop, text, len, stop, out, found + here) end
end

(* ============================================================
   reporting: the copies
   ============================================================ *)

(* The definitions among found whose lines the hunks of diff[section_start, section_stop) add to *)
fun _changed_definitions {dl,tl:agz}{dn,tn:pos}{section_stop:nat | section_stop <= dn}
  {section_start:nat | section_start <= section_stop}{len:nat | len <= tn}{count,kept_count:nat}
  .<count>.
  (diff: !$A.borrow(byte, dl, dn), section_start: int section_start, section_stop: int section_stop,
   text: !$A.borrow(byte, tl, tn), found: definitions(len, count), kept: definitions(len, kept_count))
  : [after:nat] definitions(len, after) =
  case+ found of
  | ~Definitions_end() => kept
  | ~Definitions_more(start, stop, rest) =>
    if _lines_added(diff, section_stop, section_start, line_of(text, start), line_of(text, stop)) then
      _changed_definitions(diff, section_start, section_stop, text, rest, Definitions_more(start, stop, kept))
    else _changed_definitions(diff, section_start, section_stop, text, rest, kept)

fun _free_definitions {len:nat}{count:nat} .<count>. (found: definitions(len, count)): void =
  case+ found of
  | ~Definitions_end() => ()
  | ~Definitions_more(_, _, rest) => _free_definitions(rest)

(* The definitions of other[0, other_len) (the file at other_path[0, other_path_len)) that are
   copies of text[start, stop), the one at start itself aside when same_file: a finding each about
   the path diff[path_start, path_stop), appended to out: found and how many more. A tail call for
   each definition, the list read without unfolding it (keyword: text-lint tail calls, #1213) *)
fun _copies_of {dl,tl,ol,pl:agz}{dn,tn,on,pn:pos}{path_start,path_stop:nat | path_start <= path_stop;
  path_stop <= dn}{start,stop:nat | start <= stop; stop <= tn}{other_len:nat | other_len <= on}
  {other_path_len:nat | other_path_len <= pn; other_path_len <= $B.BUILDER_CAP}{count:nat} .<count>.
  (diff: !$A.borrow(byte, dl, dn), path_start: int path_start, path_stop: int path_stop,
   text: !$A.borrow(byte, tl, tn), start: int start, stop: int stop,
   other: !$A.borrow(byte, ol, on), other_definitions: !definitions(other_len, count),
   other_path: !$A.borrow(byte, pl, pn), other_path_len: int other_path_len, same_file: bool,
   out: !$B.sized_rope, found: int): int =
  case+ other_definitions of
  | Definitions_end() => found
  | Definitions_more(other_start, other_stop, rest) => let
      val copied = ~(same_file && other_start = start)
        && same_tokens(text, start, stop, other, other_start, other_stop)
      val here =
        (if copied then let
           var other_name : $B.builder(0) = $B.create()
           val () = put_range(other_path, 0, other_path_len, other_name)
           val @(name_array, name_len) = $B.to_arr(other_name)
           val () = put_finding(out, diff, path_start, path_stop,
             Copied_definition(line_of(text, start), name_array, name_len, line_of(other, other_start)))
         in 1 end
         else 0): int
    in
      _copies_of(diff, path_start, path_stop, text, start, stop, other, rest, other_path,
        other_path_len, same_file, out, found + here)
    end

(* The copies of each changed definition of text among the definitions of other: found and how
   many more (keyword: text-lint tail calls, #1213) *)
fun _copies_in {dl,tl,ol,pl:agz}{dn,tn,on,pn:pos}{path_start,path_stop:nat | path_start <= path_stop;
  path_stop <= dn}{len:nat | len <= tn}{other_len:nat | other_len <= on}
  {other_path_len:nat | other_path_len <= pn; other_path_len <= $B.BUILDER_CAP}{count,other_count:nat}
  .<count>.
  (diff: !$A.borrow(byte, dl, dn), path_start: int path_start, path_stop: int path_stop,
   text: !$A.borrow(byte, tl, tn), changed: !definitions(len, count),
   other: !$A.borrow(byte, ol, on), other_definitions: !definitions(other_len, other_count),
   other_path: !$A.borrow(byte, pl, pn), other_path_len: int other_path_len, same_file: bool,
   out: !$B.sized_rope, found: int): int =
  case+ changed of
  | Definitions_end() => found
  | Definitions_more(start, stop, rest) =>
    _copies_in(diff, path_start, path_stop, text, rest, other, other_definitions, other_path, other_path_len,
      same_file, out, _copies_of(diff, path_start, path_stop, text, start, stop, other, other_definitions,
        other_path, other_path_len, same_file, out, found))

(* The copies of the changed definitions of text (the file at diff[path_start, path_stop)) in the
   file at the path other_path[0, other_path_len) *)
fn _copies_in_file {dl,tl,pl:agz}{dn,tn,pn:pos}{path_start,path_stop:nat | path_start <= path_stop;
  path_stop <= dn; path_stop - path_start <= 4096}{len:nat | len <= tn}
  {other_path_len:nat | other_path_len <= pn; other_path_len < 524288}{count:nat}
  (diff: !$A.borrow(byte, dl, dn), path_start: int path_start, path_stop: int path_stop,
   text: !$A.borrow(byte, tl, tn), changed: !definitions(len, count),
   other_path: !$A.borrow(byte, pl, pn), other_path_len: int other_path_len, out: !$B.sized_rope): int = let
  val @(whole, other_array, other_len, unread) = _read_or_finding(out, other_path, 0, other_path_len)
  val @(other_frozen, other_view) = $A.freeze<byte>(other_array)
  val found =
    (if whole then let
       val other_definitions = definitions_of(other_view, other_len)
       val copies = _copies_in(diff, path_start, path_stop, text, changed, other_view, other_definitions,
         other_path, other_path_len, spans_equal(diff, path_start, path_stop, other_path, 0, other_path_len), out, 0)
       val () = _free_definitions(other_definitions)
     in copies end
     else unread): int
  val () = $A.drop<byte>(other_frozen, other_view)
  val () = $A.free<byte>($A.thaw<byte>(other_frozen))
in found end

(* The copies in each .bats file of the directory directory[0, directory_len) but a test module:
   entries i and after, found and how many more (keyword: text-lint tail calls, #1213) *)
fun _copies_in_entries {dl,tl,yl:agz}{dn,tn,yn:pos}{path_start,path_stop:nat | path_start <= path_stop;
  path_stop <= dn; path_stop - path_start <= 4096}{len:nat | len <= tn}
  {directory_len:nat | directory_len <= yn; directory_len <= 8192}{count:nat}{entry_count:nat}
  {i:nat | i <= entry_count} .<entry_count - i>.
  (diff: !$A.borrow(byte, dl, dn), path_start: int path_start, path_stop: int path_stop,
   text: !$A.borrow(byte, tl, tn), changed: !definitions(len, count),
   directory: !$A.borrow(byte, yl, yn), directory_len: int directory_len,
   entries: !$F.entries(entry_count), entry_count: int entry_count, i: int i, out: !$B.sized_rope,
   found: int): int =
  if i >= entry_count then found
  else let
    val name = $A.alloc<byte>(1024)
    val name_len = $F.entries_name(entries, i, name, 1024)
    val @(name_frozen, name_view) = $A.freeze<byte>(name)
    var other : $B.builder(0) = $B.create()
    val () = put_range(directory, 0, directory_len, other)
    val () = $B.put_char(other, 47)
    val () = put_range(name_view, 0, name_len, other)
    val checked = _ends_with(name_view, 0, name_len, ".bats") && ~_is_test_module(name_view, 0, name_len)
    val () = $A.drop<byte>(name_frozen, name_view)
    val () = $A.free<byte>($A.thaw<byte>(name_frozen))
    val @(other_array, other_len) = $B.to_arr(other)
    val @(other_frozen, other_view) = $A.freeze<byte>(other_array)
    val here =
      (if checked then _copies_in_file(diff, path_start, path_stop, text, changed, other_view, other_len, out)
       else 0): int
    val () = $A.drop<byte>(other_frozen, other_view)
    val () = $A.free<byte>($A.thaw<byte>(other_frozen))
  in _copies_in_entries(diff, path_start, path_stop, text, changed, directory, directory_len,
    entries, entry_count, i + 1, out, found + here) end

(* The copies in the directory below (src or src/bin) of the package of the file at
   diff[path_start, path_stop), whose src/ starts at source, named as that path names it (so the
   file itself is found as itself): nothing when it is not there; a finding when it cannot be
   listed *)
fn _copies_in_directory {dl,tl:agz}{dn,tn:pos}{path_start,path_stop:nat | path_start <= path_stop;
  path_stop <= dn; path_stop - path_start <= 4096}{source:nat | path_start <= source; source <= path_stop}
  {len:nat | len <= tn}{count:nat}{below_len:nat | below_len <= 16}
  (diff: !$A.borrow(byte, dl, dn), path_start: int path_start, path_stop: int path_stop,
   source: int source, text: !$A.borrow(byte, tl, tn), changed: !definitions(len, count),
   below: string below_len, out: !$B.sized_rope): int = let
  var directory : $B.builder(0) = $B.create()
  val () = put_range(diff, path_start, source, directory)
  val () = $B.bput(directory, below)
  val @(directory_array, directory_len) = $B.to_arr(directory)
  val @(directory_frozen, directory_view) = $A.freeze<byte>(directory_array)
  val found =
    (if ~$F.file_exists(directory_view, 524288) then 0
     else
       (case+ list_directory(directory_view, directory_len) of
        | ~$R.ok(entries) => let
            val copies = _copies_in_entries(diff, path_start, path_stop, text, changed, directory_view,
              directory_len, entries, $F.entries_count(entries), 0, out, 0)
            val () = $F.entries_free(entries)
          in copies end
        | ~$R.err(_) => let
            val () = put_finding(out, directory_view, 0, directory_len, Directory_not_listed())
          in 1 end)): int
  val () = $A.drop<byte>(directory_frozen, directory_view)
  val () = $A.free<byte>($A.thaw<byte>(directory_frozen))
in found end

(* ============================================================
   mutants
   ============================================================ *)

(* Where the first letter of the string literal whose bytes after the quote are text[i, stop)
   is, else stop: an escape's byte is not one *)
fun _first_letter {l:agz}{n:pos}{stop:nat | stop <= n}{i:nat | i <= stop} .<stop - i>.
  (text: !$A.borrow(byte, l, n), stop: int stop, i: int i): [j:nat | i <= j; j <= stop] int j =
  if i >= stop then stop
  else let
    val c = byte2int0($A.read<byte>(text, i))
  in
    if c = 92 then (if i + 2 <= stop then _first_letter(text, stop, i + 2) else stop)
    else if (c >= 65 && c <= 90) || (c >= 97 && c <= 122) then i
    else _first_letter(text, stop, i + 1)
  end

(* Whether text[i, stop) has a string literal with a letter *)
fun _has_words {l:agz}{n:pos}{stop:nat | stop <= n}{i:nat | i <= stop} .<stop - i>.
  (text: !$A.borrow(byte, l, n), stop: int stop, i: int i): bool = let
  val @(start, token_stop) = next_token(text, stop, i)
in
  if start >= token_stop then false
  else if is_string(text, start, token_stop) && _first_letter(text, token_stop, start + 1) < token_stop then true
  else _has_words(text, stop, token_stop)
end

(* The letter c in the other case *)
fn _other_case (c: int): [v:nat | v < 256] int v =
  if c >= 97 then $AR.low_byte(c - 32) else $AR.low_byte(c + 32)

(* text[copied, len) appended to out, with the first letter of each string literal of text[i,
   body_stop) in the other case *)
fun _put_words_changed {l:agz}{n:pos}{len:nat | len <= n}{body_stop:nat | body_stop <= len}
  {i:nat | i <= body_stop}{copied:nat | copied <= i} .<body_stop - i>.
  (text: !$A.borrow(byte, l, n), len: int len, body_stop: int body_stop, i: int i,
   copied: int copied, out: !$B.sized_rope): void = let
  val @(start, stop) = next_token(text, body_stop, i)
in
  if start >= stop then $B.sized_rope_copy(out, text, copied, len)
  else if ~is_string(text, start, stop) then _put_words_changed(text, len, body_stop, stop, copied, out)
  else let
    val letter = _first_letter(text, stop, start + 1)
  in
    if letter >= stop then _put_words_changed(text, len, body_stop, stop, copied, out)
    else let
      val () = $B.sized_rope_copy(out, text, copied, letter)
      val () = $B.sized_rope_put(out, _other_case(byte2int0($A.read<byte>(text, letter))))
    in _put_words_changed(text, len, body_stop, stop, letter + 1, out) end
  end
end

(* The file text[0, len) with the arm whose body is text[body_start, body_stop) changed so *)
fn _mutant {l:agz}{n:pos}{len:nat | len <= n}{body_start,body_stop:nat | body_start <= body_stop;
  body_stop <= len}
  (text: !$A.borrow(byte, l, n), len: int len, body_start: int body_start, body_stop: int body_stop,
   kind: mutant_kind): $B.sized_rope = let
  val out = $B.sized_rope_create()
  val () =
    (case+ kind of
     | Words_mutant() => _put_words_changed(text, len, body_stop, body_start, 0, out)
     | Stop_mutant() => let
         val () = $B.sized_rope_copy(out, text, 0, body_start)
         val () = $B.sized_rope_bput(out, "(let val () = exit_void(97) in ")
         val () = $B.sized_rope_copy(out, text, body_start, body_stop)
         val () = $B.sized_rope_bput(out, " end)")
       in $B.sized_rope_copy(out, text, body_stop, len) end): void
in out end

(* How a run is judged: it passed (it exited 0), it failed (it exited with another status), or it
   could not be judged (it did not exit: it was not started, a signal ended it, its wait failed, ...;
   or its directory could not be entered; process's one line for it is on standard error), or it
   ran past its time (timeout's exit status 124: it stopped the run) *)
#pub datatype verdict =
  | Passed
  | Failed
  | Timed_out
  | Not_judged

(* The verdict of a run in a directory: Passed for an exit with status 0 and Failed for any other
   exit, with no line (the run's output is dropped, so process's step "read its standard error
   above" would name nothing), except status 124, which is Timed_out (timeout's status for a run it
   stopped), and 125, 126 and 127 (timeout's own: it failed, the program is not executable, the
   program is not found), which are Not_judged with a line on standard error; Not_judged, with process's one message for it
   (run_directory_failure_message: the command, how it ended or the directory not entered, its
   standard error, the step) on standard error, for a run that did not exit *)
#pub fn verdict_of (ran: $R.result($P.run_exit, $P.run_directory_failure)): verdict

implement verdict_of (ran) =
  case+ ran of
  | ~$R.ok(~$P.run_exit_mk(status, output, error_text)) => let
      val () = discard_rope(output)
      val () = discard_rope(error_text)
      val () = (if status >= 125 && status <= 127 then
        prerrln! ("timeout could not run the step (exit status ", status, "): check that the program is installed, executable and on PATH")
        else ())
    in
      if status = 0 then Passed()
      else if status = 124 then Timed_out()
      else if status >= 125 && status <= 127 then Not_judged()
      else Failed()
    end
  | ~$R.err(failure) => let
      val () = print_rope_to(Standard_error(), $P.run_directory_failure_message(failure))
    in Not_judged() end

(* Whether package[0, package_len) followed by the text below is there *)
fn _is_there {kl:agz}{kn:pos}{package_len:nat | package_len <= kn; package_len <= 4096}
  {below_len:nat | below_len <= 64}
  (package: !$A.borrow(byte, kl, kn), package_len: int package_len, below: string below_len): bool = let
  var path : $B.builder(0) = $B.create()
  val () = put_range(package, 0, package_len, path)
  val () = $B.bput(path, below)
  val @(path_array, _) = $B.to_arr(path)
  val @(path_frozen, path_view) = $A.freeze<byte>(path_array)
  val there = $F.file_exists(path_view, 524288)
  val () = $A.drop<byte>(path_frozen, path_view)
  val () = $A.free<byte>($A.thaw<byte>(path_frozen))
in there end

(* The number as one argument *)
fn _number_argument (number: int): $P.arg_entry = let
  var out : $B.builder(0) = $B.create()
  val () = $B.put_int(out, number)
  val @(array, used) = $B.to_arr(out)
in @(array, used) end

(* The program run with the arguments in the package's directory, stopped after seconds seconds
   (coreutils' timeout, the third-party program used as it is: a run past its time is stopped
   and exits 124, which verdict_of says as Timed_out): the package's bytes with a zero after
   them, the zero proved in the array's own cells (process's run_status_in_directory_proved takes
   the directory as bytes, a package's being bytes of the arguments) *)
fn _in_package {kl:agz}{kn:pos}{package_len:nat | package_len <= kn; package_len <= 4096}{program_len:nat | program_len <= 4096}
  (package: !$A.borrow(byte, kl, kn), package_len: int package_len, seconds: int, program: string program_len,
   arguments: $L.listv($P.arg_entry)): verdict = let
  var directory : $B.builder(0) = $B.create()
  val () = put_range(package, 0, package_len, directory)
  val () = $B.put_char(directory, 0)
  val @(directory_array, directory_length) = $B.to_arr(directory)
  val (cells | cell_array) = $A.barr_of_arr(directory_array)
  val (set | cell_array) = $A.barr_set(cell_array, directory_length - 1, 0)
  prval length_ok = $A.setc_len(set, cells)
  prval nul_ok = $A.setc_nth_same(set)
  prval nul = $P.NUL_mk(length_ok, nul_ok)
  val @(frozen, view) = $A.barr_freeze(cell_array)
  val answer = $P.run_status_in_directory_proved(nul | "timeout", view, 524288,
    $L.list_vt_cons(_number_argument(seconds), $L.list_vt_cons(text_argument(program), arguments)))
  val () = $A.cborrow_drop(frozen, view)
  val () = $A.barr_free($A.barr_thaw(frozen))
in verdict_of(answer) end

(* bats with the words and --repository repository[start, stop), in the package's directory *)
fn _bats_with {kl,rl:agz}{kn,rn:pos}{package_len:nat | package_len <= kn; package_len <= 4096}
  {start,stop:nat | start <= stop; stop <= rn; stop - start <= 4096}
  (package: !$A.borrow(byte, kl, kn), package_len: int package_len, seconds: int, words: $L.listv($P.arg_entry),
   repository: !$A.borrow(byte, rl, rn), start: int start, stop: int stop): verdict =
  _in_package(package, package_len, seconds, "bats",
    $L.append<$P.arg_entry>(words,
      $L.list_vt_cons(text_argument("--repository"),
      $L.list_vt_cons(range_argument("", repository, start, stop), $L.list_vt_nil()))))

(* bats with the command and --repository repository[start, stop), in the package's directory *)
fn _bats {kl,rl:agz}{kn,rn:pos}{package_len:nat | package_len <= kn; package_len <= 4096}
  {start,stop:nat | start <= stop; stop <= rn; stop - start <= 4096}{command_len:nat | command_len <= 4096}
  (package: !$A.borrow(byte, kl, kn), package_len: int package_len, seconds: int, command: string command_len,
   repository: !$A.borrow(byte, rl, rn), start: int start, stop: int stop): verdict =
  _in_package(package, package_len, seconds, "bats",
    $L.list_vt_cons(text_argument(command),
    $L.list_vt_cons(text_argument("--repository"),
    $L.list_vt_cons(range_argument("", repository, start, stop), $L.list_vt_nil()))))

(* The script of the package's directory at the path script (from it; below is "/" and the
   path), with the repository, when it is there; Passed when it is not *)
fn _script {kl,rl:agz}{kn,rn:pos}{package_len:nat | package_len <= kn; package_len <= 4096}
  {start,stop:nat | start <= stop; stop <= rn; stop - start <= 4096}
  {script_len:nat | script_len <= 64}{below_len:nat | below_len <= 64}
  (package: !$A.borrow(byte, kl, kn), package_len: int package_len, seconds: int, script: string script_len,
   below: string below_len, repository: !$A.borrow(byte, rl, rn), start: int start, stop: int stop): verdict =
  if _is_there(package, package_len, below) then
    _in_package(package, package_len, seconds, script,
      $L.list_vt_cons(range_argument("", repository, start, stop), $L.list_vt_nil()))
  else Passed()

(* The tests of the package whose names hold the name text[name_start, name_stop) (bats test
   --filter): a run that passes selects nothing or tests that pass *)
fn _bats_filtered {kl,rl,tl:agz}{kn,rn,tn:pos}{package_len:nat | package_len <= kn; package_len <= 4096}
  {start,stop:nat | start <= stop; stop <= rn; stop - start <= 4096}
  {name_start,name_stop:nat | name_start <= name_stop; name_stop <= tn; name_stop - name_start <= 4096}
  (package: !$A.borrow(byte, kl, kn), package_len: int package_len, seconds: int,
   repository: !$A.borrow(byte, rl, rn), start: int start, stop: int stop,
   text: !$A.borrow(byte, tl, tn), name_start: int name_start, name_stop: int name_stop): verdict =
  _in_package(package, package_len, seconds, "bats",
    $L.list_vt_cons(text_argument("test"),
    $L.list_vt_cons(text_argument("--filter"),
    $L.list_vt_cons(range_argument("", text, name_start, name_stop),
    $L.list_vt_cons(text_argument("--repository"),
    $L.list_vt_cons(range_argument("", repository, start, stop), $L.list_vt_nil()))))))

(* Step step of the package's run: 0 bats check, 1 bats build (a package with a src/bin/; bats
   build refuses a library, whose C bats test builds), 2 bats test --filter with the name of the
   definition the change is in (text[name_start, name_stop), when it is not empty: the tests whose
   names hold it, which pass when they select nothing), 3 bats test (all the tests), 4
   tests/static/run.sh (when it is there), 5 bats fixtures tests/static (when tests/static is there
   and has no run.sh: the two forms of package-check.yml's Static tests steps, #523, so a library on
   either is judged by its static tests, #1042), 6 tests/dynamic/run.sh (when it is there). A step
   runs when the one before passed, so a failure of step 2 is the catch and the run of all the tests
   does not follow it. *)
fn _step {kl,rl,tl:agz}{kn,rn,tn:pos}{package_len:nat | package_len <= kn; package_len <= 4096}
  {start,stop:nat | start <= stop; stop <= rn; stop - start <= 4096}
  {name_start,name_stop:nat | name_start <= name_stop; name_stop <= tn; name_stop - name_start <= 4096}
  (package: !$A.borrow(byte, kl, kn), package_len: int package_len, seconds: int,
   repository: !$A.borrow(byte, rl, rn), start: int start, stop: int stop,
   text: !$A.borrow(byte, tl, tn), name_start: int name_start, name_stop: int name_stop, step: int): verdict =
  if step = 0 then _bats(package, package_len, seconds, "check", repository, start, stop)
  else if step = 1 then
    (if _is_there(package, package_len, "/src/bin") then _bats(package, package_len, seconds, "build", repository, start, stop)
     else Passed())
  else if step = 2 then
    (if name_start >= name_stop then Passed()
     else _bats_filtered(package, package_len, seconds, repository, start, stop, text, name_start, name_stop))
  else if step = 3 then _bats(package, package_len, seconds, "test", repository, start, stop)
  else if step = 4 then
    _script(package, package_len, seconds, "tests/static/run.sh", "/tests/static/run.sh", repository, start, stop)
  else if step = 5 then
    (if _is_there(package, package_len, "/tests/static")
        && ~_is_there(package, package_len, "/tests/static/run.sh") then
       _bats_with(package, package_len, seconds,
         $L.list_vt_cons(text_argument("fixtures"), $L.list_vt_cons(text_argument("tests/static"), $L.list_vt_nil())),
         repository, start, stop)
     else Passed())
  else _script(package, package_len, seconds, "tests/dynamic/run.sh", "/tests/dynamic/run.sh", repository, start, stop)

(* The command of step step (2 to 6) of _step, which a baseline that fails there names *)
fn _tests_command (step: int): tests_command =
  if step <= 3 then Tests_unit()
  else if step = 4 then Tests_static_script()
  else if step = 5 then Tests_static_fixtures()
  else Tests_dynamic_script()

(* The package's steps from step to 6, each run when the one before passed: the verdict, and the
   step it is about (the first that did not pass) *)
fun _steps {kl,rl,tl:agz}{kn,rn,tn:pos}{package_len:nat | package_len <= kn; package_len <= 4096}
  {start,stop:nat | start <= stop; stop <= rn; stop - start <= 4096}
  {name_start,name_stop:nat | name_start <= name_stop; name_stop <= tn; name_stop - name_start <= 4096}
  {step:nat | step <= 7} .<7 - step>.
  (package: !$A.borrow(byte, kl, kn), package_len: int package_len, seconds: int,
   repository: !$A.borrow(byte, rl, rn), start: int start, stop: int stop,
   text: !$A.borrow(byte, tl, tn), name_start: int name_start, name_stop: int name_stop, step: int step)
  : @(verdict, int) =
  if step >= 7 then @(Passed(), step)
  else
    (case+ _step(package, package_len, seconds, repository, start, stop, text, name_start, name_stop, step) of
     | Passed() => _steps(package, package_len, seconds, repository, start, stop, text, name_start, name_stop, step + 1)
     | Failed() => @(Failed(), step)
     | Timed_out() => @(Timed_out(), step)
     | Not_judged() => @(Not_judged(), step))

(* What the run of the package's steps says, for the package with no change (baseline) or for
   the arm at line of the file at diff[path_start, path_stop) changed so (kind), appended to out:
   how many findings, whether the arms may be changed (the baseline passed), and whether the
   check goes on (a run that could not be judged stops it; its line is on standard error) *)
fn _said {dl,kl:agz}{dn,kn:pos}{path_start,path_stop:nat | path_start <= path_stop; path_stop <= dn}
  {package_len:nat | package_len <= kn}
  (out: !$B.sized_rope, diff: !$A.borrow(byte, dl, dn), path_start: int path_start, path_stop: int path_stop,
   package: !$A.borrow(byte, kl, kn), package_len: int package_len, seconds: int, line: int, kind: mutant_kind,
   baseline: bool, ended: @(verdict, int)): @(int, bool, bool) = let
  val @(verdict, step) = ended
in
  case+ verdict of
  | Timed_out() =>
    if baseline then let
      val () = put_finding(out, package, 0, package_len, Package_timed_out(step, seconds))
    in @(1, false, true) end
    else let
      val () = put_finding(out, diff, path_start, path_stop, Mutant_timed_out(line, kind, step, seconds))
    in @(1, true, true) end
  | Passed() =>
    if baseline then @(0, true, true)
    else let
      val () = put_finding(out, diff, path_start, path_stop, Mutant_survived(line, kind))
    in @(1, true, true) end
  | Failed() =>
    if baseline then let
      val () = put_finding(out, package, 0, package_len,
        (if step <= 1 then Package_not_built() else Package_tests_fail(_tests_command(step))): finding)
    in @(1, false, true) end
    else if step <= 1 then let
      val () = put_finding(out, diff, path_start, path_stop, Mutant_never_built(line, kind))
    in @(1, true, true) end
    else let
      val () = $B.sized_rope_copy(out, diff, path_start, path_stop)
      val () = _put_line(out, line)
      val () = $B.sized_rope_bput(out, "caught, with the arm's handling ")
      val () = put_mutant_kind(out, kind)
    in let val () = $B.sized_rope_bput(out, "\n") in @(0, true, true) end end
  | Not_judged() => @(0, false, false)
end

(* The arm at line whose body is text[body_start, body_stop) changed (its words when it has some,
   else a stop), written over the file at file[0, file_len) (text[0, len) is what it holds), the
   package's steps run, and the file put back: how many findings, appended to out, and whether
   the check goes on *)
fn _attempt {dl,fl,tl,kl,rl:agz}{dn,file_size,tn,kn,rn:pos}{path_start,path_stop:nat | path_start <= path_stop;
  path_stop <= dn}{file_len:nat | file_len <= file_size; file_len < 524288}{len:nat | len <= tn}
  {body_start,body_stop:nat | body_start <= body_stop; body_stop <= len}
  {name_start,name_stop:nat | name_start <= name_stop; name_stop <= len; name_stop - name_start <= 4096}
  {package_len:nat | package_len <= kn; package_len <= 4096}
  {start,stop:nat | start <= stop; stop <= rn; stop - start <= 4096}
  (out: !$B.sized_rope, diff: !$A.borrow(byte, dl, dn), path_start: int path_start, path_stop: int path_stop,
   file: !$A.borrow(byte, fl, file_size), file_len: int file_len, text: !$A.borrow(byte, tl, tn), len: int len,
   line: int, body_start: int body_start, body_stop: int body_stop,
   name_start: int name_start, name_stop: int name_stop,
   package: !$A.borrow(byte, kl, kn), package_len: int package_len, seconds: int,
   repository: !$A.borrow(byte, rl, rn), start: int start, stop: int stop): @(int, bool) = let
  val kind = (if _has_words(text, body_stop, body_start) then Words_mutant() else Stop_mutant()): mutant_kind
  val @(found, _, goes_on) =
    (if write_rope_file(file, file_len, _mutant(text, len, body_start, body_stop, kind)) then
       _said(out, diff, path_start, path_stop, package, package_len, seconds, line, kind, false,
         _steps(package, package_len, seconds, repository, start, stop, text, name_start, name_stop, 0))
     else let
       val () = put_finding(out, diff, path_start, path_stop, Mutant_not_written())
     in @(1, false, false) end): @(int, bool, bool)
  val original = $B.sized_rope_create()
  val () = $B.sized_rope_copy(original, text, 0, len)
in
  if write_rope_file(file, file_len, original) then @(found, goes_on)
  else let
    val () = put_finding(out, diff, path_start, path_stop, File_not_restored())
  in @(found + 1, false) end
end

fun _free_arms {len:nat}{count:nat} .<count>. (arms: arms(len, count)): void =
  case+ arms of
  | ~Arms_end() => ()
  | ~Arms_more(_, _, _, _, _, _, rest) => _free_arms(rest)

(* The changed arms of matches of constructors judged, outside tests and proofs, the package's
   steps run first with no change (tested: they were and passed): how many findings, and
   whether the check goes on *)
fun _mutate_arms {dl,fl,tl,kl,rl:agz}{dn,file_size,tn,kn,rn:pos}{section_stop:nat | section_stop <= dn}
  {section_start:nat | section_start <= section_stop}
  {path_start,path_stop:nat | path_start <= path_stop; path_stop <= dn}
  {file_len:nat | file_len <= file_size; file_len < 524288}{len:nat | len <= tn}
  {package_len:nat | package_len <= kn; package_len <= 4096}
  {start,stop:nat | start <= stop; stop <= rn; stop - start <= 4096}{count:nat} .<count>.
  (out: !$B.sized_rope, diff: !$A.borrow(byte, dl, dn), section_start: int section_start,
   section_stop: int section_stop, path_start: int path_start, path_stop: int path_stop,
   file: !$A.borrow(byte, fl, file_size), file_len: int file_len,
   text: !$A.borrow(byte, tl, tn), len: int len, arms: arms(len, count),
   package: !$A.borrow(byte, kl, kn), package_len: int package_len, seconds: int,
   repository: !$A.borrow(byte, rl, rn), start: int start, stop: int stop, tested: bool): @(int, bool) =
  case+ arms of
  | ~Arms_end() => @(0, true)
  | ~Arms_more(pattern_start, _, body_start, body_stop, excluded, constructors, rest) =>
    if ~constructors || excluded
       || ~_lines_added(diff, section_stop, section_start, line_of(text, pattern_start), line_of(text, body_stop)) then
      _mutate_arms(out, diff, section_start, section_stop, path_start, path_stop, file, file_len, text, len,
        rest, package, package_len, seconds, repository, start, stop, tested)
    else let
      val @(baseline_found, passed, baseline_goes_on) =
        (if tested then @(0, true, true)
         else _said(out, diff, path_start, path_stop, package, package_len, seconds, 0, Stop_mutant(), true,
           _steps(package, package_len, seconds, repository, start, stop, text, 0, 0, 0))): @(int, bool, bool)
    in
      if ~passed || ~baseline_goes_on then let
        val () = _free_arms(rest)
      in @(baseline_found, baseline_goes_on) end
      else let
        val @(name_start, name_stop) = definition_name_of(text, len, pattern_start)
        val @(found, goes_on) = _attempt(out, diff, path_start, path_stop, file, file_len, text, len,
          line_of(text, pattern_start), body_start, body_stop, name_start, name_stop, package, package_len,
          seconds, repository, start, stop)
      in
        if goes_on then let
          val @(more, still) = _mutate_arms(out, diff, section_start, section_stop, path_start, path_stop,
            file, file_len, text, len, rest, package, package_len, seconds, repository, start, stop, true)
        in @(found + more, still) end
        else let
          val () = _free_arms(rest)
        in @(found, false) end
      end
    end

(* ============================================================
   The checks over the files of the diff
   ============================================================ *)

(* The seconds each run of a step of a package may take before it is stopped (a bats check or a
   bats test of the sample takes seconds; the longest run seen of a real package is minutes) *)
#pub macdef STEP_SECONDS = 900

(* A check of review: reporting (check 2) or mutants (check 1) *)
#pub datatype review_check =
  | Check_reporting
  | Check_mutants

(* The check of the file at diff[path_start, path_stop), whose hunks are in diff[section_start,
   section_stop) and whose text is text[0, len): how many findings, and whether the check goes on *)
fn _check_text {dl,tl,rl:agz}{dn,tn,rn:pos}{section_stop:nat | section_stop <= dn}
  {section_start:nat | section_start <= section_stop}
  {path_start,path_stop:nat | path_start <= path_stop; path_stop <= dn; path_stop - path_start <= 4096}
  {len:nat | len <= tn}{start,stop:nat | start <= stop; stop <= rn; stop - start <= 4096}
  (check: review_check, diff: !$A.borrow(byte, dl, dn), section_start: int section_start,
   section_stop: int section_stop, path_start: int path_start, path_stop: int path_stop,
   text: !$A.borrow(byte, tl, tn), len: int len, seconds: int, repository: !$A.borrow(byte, rl, rn),
   start: int start, stop: int stop, out: !$B.sized_rope): @(int, bool) = let
  var package : $B.builder(0) = $B.create()
  val () = _put_package(diff, path_start, path_stop, package)
  val @(package_array, package_len) = $B.to_arr(package)
  val @(package_frozen, package_view) = $A.freeze<byte>(package_array)
  val result =
    (case+ check of
     | Check_reporting() => let
         val matches = _matches(diff, section_start, section_stop, path_start, path_stop, text, len, 0, out, 0)
         val changed =
           (if _is_test_module(diff, path_start, path_stop) then Definitions_end()
            else _changed_definitions(diff, section_start, section_stop, text, definitions_of(text, len),
              Definitions_end())): [count:nat] definitions(len, count)
         val @(source, _) = _source_start(diff, path_stop, path_start, false)
         val in_source = _copies_in_directory(diff, path_start, path_stop, source, text, changed, "src", out)
         val in_binaries = _copies_in_directory(diff, path_start, path_stop, source, text, changed,
           "src/bin", out)
         val () = _free_definitions(changed)
       in @(matches + in_source + in_binaries, true) end
     | Check_mutants() =>
       if _is_test_module(diff, path_start, path_stop) then @(0, true)
       else let
         var file : $B.builder(0) = $B.create()
         val () = put_range(diff, path_start, path_stop, file)
         val @(file_array, file_len) = $B.to_arr(file)
         val @(file_frozen, file_view) = $A.freeze<byte>(file_array)
         val mutated = _mutate_arms(out, diff, section_start, section_stop, path_start, path_stop,
           file_view, file_len, text, len, arms_of(text, len), package_view, package_len, seconds, repository,
           start, stop, false)
         val () = $A.drop<byte>(file_frozen, file_view)
         val () = $A.free<byte>($A.thaw<byte>(file_frozen))
       in mutated end): @(int, bool)
  val () = $A.drop<byte>(package_frozen, package_view)
  val () = $A.free<byte>($A.thaw<byte>(package_frozen))
in result end

(* The check of the files of diff[i, limit): earlier and how many more findings, and whether the
   check goes on (keyword: text-lint tail calls, #1213) *)
fun _files {dl,rl:agz}{dn,rn:pos}{limit:nat | limit <= dn}{i:nat | i <= limit}
  {start,stop:nat | start <= stop; stop <= rn; stop - start <= 4096} .<limit - i>.
  (check: review_check, diff: !$A.borrow(byte, dl, dn), limit: int limit, i: int i, seconds: int,
   repository: !$A.borrow(byte, rl, rn), start: int start, stop: int stop, out: !$B.sized_rope,
   earlier: int): @(int, bool) = let
  val section_start = _file_start(diff, limit, i)
in
  if section_start >= limit then @(earlier, true)
  else let
    val section_stop = _file_start(diff, limit, _next_line(diff, limit, section_start))
    val @(path_start, path_stop) = _path_span(diff, section_stop, section_start)
    val @(found, goes_on) =
      (if path_stop - path_start > 4096 then let
         val () = put_finding(out, diff, path_start, path_start + 64, Path_too_long())
       in @(1, true) end
       else if ~is_source_path(diff, path_start, path_stop) then @(0, true)
       else let
         val @(whole, text_array, len, unread) = _read_or_finding(out, diff, path_start, path_stop)
         val @(text_frozen, text_view) = $A.freeze<byte>(text_array)
         val checked =
           (if whole then _check_text(check, diff, section_start, section_stop, path_start, path_stop,
              text_view, len, seconds, repository, start, stop, out)
            else @(unread, true)): @(int, bool)
         val () = $A.drop<byte>(text_frozen, text_view)
         val () = $A.free<byte>($A.thaw<byte>(text_frozen))
       in checked end): @(int, bool)
  in
    if goes_on then _files(check, diff, limit, section_stop, seconds, repository, start, stop, out, earlier + found)
    else @(earlier + found, false)
  end
end

(* The check over the files of the changes diff[0, limit), with the package repository
   repository[start, stop) (bats --repository for mutants) and seconds, the seconds each run of a
   step may take (a run that takes longer is stopped and is a finding): how many findings, appended to out,
   and whether it ran to the end (a run that could not be judged, or a file not written or put
   back, stops it; said on standard error or in out) *)
#pub fn review {dl,rl:agz}{dn,rn:pos}{limit:nat | limit <= dn}{seconds:pos}
  {start,stop:nat | start <= stop; stop <= rn; stop - start <= 4096}
  (check: review_check, diff: !$A.borrow(byte, dl, dn), limit: int limit, seconds: int seconds,
   repository: !$A.borrow(byte, rl, rn), start: int start, stop: int stop, out: !$B.sized_rope): @(int, bool)

implement review (check, diff, limit, seconds, repository, start, stop, out) =
  _files(check, diff, limit, 0, seconds, repository, start, stop, out, 0)
