(* review -- the checks of the bats source a change adds, for a pull request before a reviewer
   reads it (bats-lang/repository-prototype#940). Keyword: text-lint review.

   The changes are a diff without context (git diff -U0), its paths relative to the directory
   text-lint runs in. A file of it is checked when it is a .bats file under a src/ directory and
   under no tests/static/ or tests/dynamic/ directory (a library's reject fixture is wrong on
   purpose); its package is the directory that holds that src/. Only what the change adds is judged: an arm, a definition or a match is the
   change's when one of its lines is an added line of the diff.

   matches: a match of constructors (an arm has a constructor pattern) has no default arm (_ or a
   lowercase name alone), so an outcome added later does not type-check until it is named.

   copies: a definition (source.bats) is no copy of another definition of its package (the .bats
   files of its src/ and src/bin/, a _tests.bats module aside): the same tokens, names and
   constants aside, is a copy.

   mutants: every arm of a match of constructors, outside a _tests.bats module, a test block and a
   proof, has a test that needs its handling. The arm is changed and the package's tests are run
   again (bats check, then bats test, then tests/static/run.sh and tests/dynamic/run.sh when they
   are there, each in the package's directory with the repository given); the tests must fail.
   The change is its words (the first letter of each string literal of its body in the other case)
   when it has a string, else a stop (exit 97 before its body); a change that does not build is
   followed by the next, and an arm none of whose changes builds is a finding. The package's tests
   are first run with no change, and must pass. The file is put back after each change.

   Every finding is one line, made by put_finding from the finding's data: where, what, and the
   step to take, each from a total match. *)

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

(* Whether path[i, stop) has the component word followed by a slash (at its start, or after a
   slash) *)
fun _has_component {l:agz}{n:pos}{stop:nat | stop <= n}{start:nat | start <= stop}{i:nat | i <= stop}
  {word_len:pos} .<stop - i>.
  (path: !$A.borrow(byte, l, n), start: int start, stop: int stop, i: int i, word: string word_len): bool =
  if i >= stop then false
  else if (i = start || (i > start && byte2int0($A.read<byte>(path, i - 1)) = 47))
    && starts_with(path, stop, i, word) then true
  else _has_component(path, start, stop, i + 1, word)

(* Whether path[start, stop) ends with the text ending *)
fn _ends_with {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}{ending_len:nat}
  (path: !$A.borrow(byte, l, n), start: int start, stop: int stop, ending: string ending_len): bool = let
  val ending_len = g1u2i(string1_length(ending))
in
  if stop - start < ending_len then false
  else span_is(path, stop - ending_len, stop, ending)
end

(* Whether path[start, stop) is checked: a .bats file under a src/ and under no tests/static/ or
   tests/dynamic/ *)
#pub fn is_source_path {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (path: !$A.borrow(byte, l, n), start: int start, stop: int stop): bool

implement is_source_path (path, start, stop) =
  _ends_with(path, start, stop, ".bats") && _has_component(path, start, stop, start, "src/")
  && ~_has_component(path, start, stop, start, "tests/static/")
  && ~_has_component(path, start, stop, start, "tests/dynamic/")

(* Whether path[start, stop) is a test module, which copies and mutants leave alone *)
#pub fn is_test_module {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (path: !$A.borrow(byte, l, n), start: int start, stop: int stop): bool

implement is_test_module (path, start, stop) = _ends_with(path, start, stop, "_tests.bats")

(* Where the first src/ component of path[i, stop) starts, else stop *)
fun _source_start {l:agz}{n:pos}{stop:nat | stop <= n}{start:nat | start <= stop}{i:nat | i <= stop}
  .<stop - i>.
  (path: !$A.borrow(byte, l, n), start: int start, stop: int stop, i: int i)
  : [j:nat | i <= j; j <= stop] int j =
  if i >= stop then stop
  else if (i = start || (i > start && byte2int0($A.read<byte>(path, i - 1)) = 47))
    && starts_with(path, stop, i, "src/") then i
  else _source_start(path, start, stop, i + 1)

(* The package directory of path[start, stop), the part before its src/, written to out: "." when
   that part is empty *)
fn _put_package {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n; stop - start <= 4096}
  (path: !$A.borrow(byte, l, n), start: int start, stop: int stop,
   out: !$B.builder(0) >> [k:nat | k <= 4096] $B.builder(k)): void = let
  val source = _source_start(path, start, stop, start)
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

(* A finding of a check: at a line of the file it is about, or about the file or the package *)
#pub datavtype finding =
  | Default_arm of (int)
  | {l:agz}{k:nat | k <= $B.BUILDER_CAP}
    Copied_definition of (int, $A.arr(byte, l, $B.BUILDER_CAP), int k, int)
  | Mutant_survived of (int, mutant_kind)
  | Mutant_never_built of (int)
  | Package_not_built of ()
  | Package_tests_fail of ()
  | File_too_long of ()
  | File_not_read of ()
  | Directory_not_listed of ()
  | Mutant_not_written of ()
  | File_not_restored of ()

(* The step a finding asks for *)
datatype finding_step =
  | Match_each_constructor
  | Join_the_copies
  | Add_a_test
  | Make_the_arm_changeable
  | Build_the_package
  | Fix_the_tests
  | Split_the_file
  | Run_from_the_root
  | Check_the_directory
  | Make_it_writable
  | Put_the_file_back

fn _step_of (finding: !finding): finding_step =
  case+ finding of
  | Default_arm(_) => Match_each_constructor()
  | Copied_definition(_, _, _, _) => Join_the_copies()
  | Mutant_survived(_, _) => Add_a_test()
  | Mutant_never_built(_) => Make_the_arm_changeable()
  | Package_not_built() => Build_the_package()
  | Package_tests_fail() => Fix_the_tests()
  | File_too_long() => Split_the_file()
  | File_not_read() => Run_from_the_root()
  | Directory_not_listed() => Check_the_directory()
  | Mutant_not_written() => Make_it_writable()
  | File_not_restored() => Put_the_file_back()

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

(* The line (when there is one) and what the finding is; the finding is consumed *)
fn _put_what (out: !$B.sized_rope, finding: finding): void =
  case+ finding of
  | ~Default_arm(line) => let
      val () = _put_line(out, line)
    in $B.sized_rope_bput(out, "a match of constructors has a default arm (_ or a name alone), so a constructor added later is handled without being named") end
  | ~Copied_definition(line, other, other_len, other_line) => let
      val () = _put_line(out, line)
      val () = $B.sized_rope_bput(out, "a copy of the definition at ")
      val @(frozen, view) = $A.freeze<byte>(other)
      val () = $B.sized_rope_copy(out, view, 0, other_len)
      val () = $A.drop<byte>(frozen, view)
      val () = $A.free<byte>($A.thaw<byte>(frozen))
      val () = _put_line(out, other_line)
    in $B.sized_rope_bput(out, "the same tokens, names and constants aside") end
  | ~Mutant_survived(line, kind) => let
      val () = _put_line(out, line)
      val () = $B.sized_rope_bput(out, "the tests pass with this arm's handling ")
    in put_mutant_kind(out, kind) end
  | ~Mutant_never_built(line) => let
      val () = _put_line(out, line)
    in $B.sized_rope_bput(out, "no change of this arm builds, neither its words nor a stop before it") end
  | ~Package_not_built() => $B.sized_rope_bput(out, ": the package does not build with no change")
  | ~Package_tests_fail() => $B.sized_rope_bput(out, ": the package's tests fail with no change")
  | ~File_too_long() => $B.sized_rope_bput(out, ": the file is longer than text-lint reads (524288 bytes)")
  | ~File_not_read() => $B.sized_rope_bput(out, ": the file cannot be read")
  | ~Directory_not_listed() => $B.sized_rope_bput(out, ": the directory cannot be listed")
  | ~Mutant_not_written() => $B.sized_rope_bput(out, ": a change could not be written over the file")
  | ~File_not_restored() => $B.sized_rope_bput(out, ": the file could not be put back after a change, so it holds the change now")

fn _put_step (out: !$B.sized_rope, step: finding_step): void =
  case+ step of
  | Match_each_constructor() => $B.sized_rope_bput(out, "match each constructor by name")
  | Join_the_copies() => $B.sized_rope_bput(out, "make one function of the two, with what differs as a parameter")
  | Add_a_test() => $B.sized_rope_bput(out, "add a test that fails without this arm's handling")
  | Make_the_arm_changeable() => $B.sized_rope_bput(out, "move the arm's handling to a function that may stop (not a proof, not <>)")
  | Build_the_package() => $B.sized_rope_bput(out, "run bats check in it and fix what it says")
  | Fix_the_tests() => $B.sized_rope_bput(out, "run its tests (bats test, tests/static/run.sh, tests/dynamic/run.sh) and fix them first")
  | Split_the_file() => $B.sized_rope_bput(out, "split it into modules")
  | Run_from_the_root() => $B.sized_rope_bput(out, "check that it is there and readable from the directory text-lint runs in, where the paths of the changes start")
  | Check_the_directory() => $B.sized_rope_bput(out, "check that it is a directory and readable")
  | Make_it_writable() => $B.sized_rope_bput(out, "make the file writable and run the check again")
  | Put_the_file_back() => $B.sized_rope_bput(out, "put it back with git checkout before anything else")

(* The line of a finding about the file or directory place[start, stop), appended to out: the
   place, the line when there is one, what, the step, and a newline; the finding is consumed *)
#pub fn put_finding {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (out: !$B.sized_rope, place: !$A.borrow(byte, l, n), start: int start, stop: int stop,
   finding: finding): void

implement put_finding (out, place, start, stop, finding) = let
  val step = _step_of(finding)
  val () = $B.sized_rope_copy(out, place, start, stop)
  val () = _put_what(out, finding)
  val () = $B.sized_rope_bput(out, ": ")
  val () = _put_step(out, step)
in $B.sized_rope_bput(out, "\n") end

(* ============================================================
   Reading
   ============================================================ *)

(* The file at the path bytes[start, stop) read whole: how the read ended, the text as an array of
   the builder's size, and its length (0 when it was not read whole) *)
fn _read_path {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n; stop - start < 524288}
  (bytes: !$A.borrow(byte, l, n), start: int start, stop: int stop)
  : @(read_end, [m:agz] $A.arr(byte, m, $B.BUILDER_CAP), [k:nat | k <= $B.BUILDER_CAP] int k) = let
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
  | Read_whole() => @(Read_whole(), array, used)
  | Read_too_long() => @(Read_too_long(), array, 0)
  | Read_failed() => @(Read_failed(), array, 0)
end

(* The finding of a read that did not end whole, about bytes[start, stop), appended to out: how
   many (0 for a whole read) *)
fn _read_finding {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (out: !$B.sized_rope, bytes: !$A.borrow(byte, l, n), start: int start, stop: int stop,
   ended: read_end): int =
  case+ ended of
  | Read_whole() => 0
  | Read_too_long() => let val () = put_finding(out, bytes, start, stop, File_too_long()) in 1 end
  | Read_failed() => let val () = put_finding(out, bytes, start, stop, File_not_read()) in 1 end

(* ============================================================
   matches
   ============================================================ *)

fn _is_default (kind: pattern_kind): bool =
  case+ kind of
  | Default_pattern() => true
  | Constructor_pattern() => false
  | Other_pattern() => false

(* The default arms of matches of constructors among the arms, each the change's (a line of its
   pattern added in the hunks of diff[section_start, section_stop)), appended to out: how many *)
fun _default_arms {dl,tl:agz}{dn,tn:pos}{section_stop:nat | section_stop <= dn}
  {section_start:nat | section_start <= section_stop}
  {path_start,path_stop:nat | path_start <= path_stop; path_stop <= dn}{len:nat | len <= tn}
  {count:nat} .<count>.
  (diff: !$A.borrow(byte, dl, dn), section_start: int section_start, section_stop: int section_stop,
   path_start: int path_start, path_stop: int path_stop, text: !$A.borrow(byte, tl, tn),
   arms: arms(len, count), out: !$B.sized_rope): int =
  case+ arms of
  | ~Arms_end() => 0
  | ~Arms_more(pattern_start, pattern_stop, _, _, kind, _, constructors, rest) => let
      val first = line_of(text, pattern_start)
      val found =
        (if constructors && _is_default(kind)
            && _lines_added(diff, section_stop, section_start, first, line_of(text, pattern_stop)) then let
           val () = put_finding(out, diff, path_start, path_stop, Default_arm(first))
         in 1 end
         else 0): int
    in found + _default_arms(diff, section_start, section_stop, path_start, path_stop, text, rest, out) end

(* ============================================================
   copies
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
   the path diff[path_start, path_stop), appended to out: how many *)
fun _copies_of {dl,tl,ol,pl:agz}{dn,tn,on,pn:pos}{path_start,path_stop:nat | path_start <= path_stop;
  path_stop <= dn}{start,stop:nat | start <= stop; stop <= tn}{other_len:nat | other_len <= on}
  {other_path_len:nat | other_path_len <= pn; other_path_len <= $B.BUILDER_CAP}{count:nat} .<count>.
  (diff: !$A.borrow(byte, dl, dn), path_start: int path_start, path_stop: int path_stop,
   text: !$A.borrow(byte, tl, tn), start: int start, stop: int stop,
   other: !$A.borrow(byte, ol, on), other_definitions: !definitions(other_len, count),
   other_path: !$A.borrow(byte, pl, pn), other_path_len: int other_path_len, same_file: bool,
   out: !$B.sized_rope): int =
  case+ other_definitions of
  | Definitions_end() => 0
  | @Definitions_more(other_start, other_stop, rest) => let
      val copied = ~(same_file && other_start = start)
        && same_tokens(text, start, stop, other, other_start, other_stop)
      val found =
        (if copied then let
           var other_name : $B.builder(0) = $B.create()
           val () = put_range(other_path, 0, other_path_len, other_name)
           val @(name_array, name_len) = $B.to_arr(other_name)
           val () = put_finding(out, diff, path_start, path_stop,
             Copied_definition(line_of(text, start), name_array, name_len, line_of(other, other_start)))
         in 1 end
         else 0): int
      val more = _copies_of(diff, path_start, path_stop, text, start, stop, other, rest, other_path,
        other_path_len, same_file, out)
      prval () = fold@(other_definitions)
    in found + more end

(* The copies of each changed definition of text among the definitions of other *)
fun _copies_in {dl,tl,ol,pl:agz}{dn,tn,on,pn:pos}{path_start,path_stop:nat | path_start <= path_stop;
  path_stop <= dn}{len:nat | len <= tn}{other_len:nat | other_len <= on}
  {other_path_len:nat | other_path_len <= pn; other_path_len <= $B.BUILDER_CAP}{count,other_count:nat}
  .<count>.
  (diff: !$A.borrow(byte, dl, dn), path_start: int path_start, path_stop: int path_stop,
   text: !$A.borrow(byte, tl, tn), changed: !definitions(len, count),
   other: !$A.borrow(byte, ol, on), other_definitions: !definitions(other_len, other_count),
   other_path: !$A.borrow(byte, pl, pn), other_path_len: int other_path_len, same_file: bool,
   out: !$B.sized_rope): int =
  case+ changed of
  | Definitions_end() => 0
  | @Definitions_more(start, stop, rest) => let
      val found = _copies_of(diff, path_start, path_stop, text, start, stop, other, other_definitions,
        other_path, other_path_len, same_file, out)
      val more = _copies_in(diff, path_start, path_stop, text, rest, other, other_definitions,
        other_path, other_path_len, same_file, out)
      prval () = fold@(changed)
    in found + more end

(* The copies of the changed definitions of text (the file at diff[path_start, path_stop)) in the
   file at the path other_path[0, other_path_len) *)
fn _copies_in_file {dl,tl,pl:agz}{dn,tn,pn:pos}{path_start,path_stop:nat | path_start <= path_stop;
  path_stop <= dn; path_stop - path_start <= 4096}{len:nat | len <= tn}
  {other_path_len:nat | other_path_len <= pn; other_path_len < 524288}{count:nat}
  (diff: !$A.borrow(byte, dl, dn), path_start: int path_start, path_stop: int path_stop,
   text: !$A.borrow(byte, tl, tn), changed: !definitions(len, count),
   other_path: !$A.borrow(byte, pl, pn), other_path_len: int other_path_len, out: !$B.sized_rope): int = let
  val @(ended, other_array, other_len) = _read_path(other_path, 0, other_path_len)
  val @(other_frozen, other_view) = $A.freeze<byte>(other_array)
  val found =
    (case+ ended of
     | Read_whole() => let
         val other_definitions = definitions_of(other_view, other_len)
         val same_file = spans_equal(diff, path_start, path_stop, other_path, 0, other_path_len)
         val copies = _copies_in(diff, path_start, path_stop, text, changed, other_view,
           other_definitions, other_path, other_path_len, same_file, out)
         val () = _free_definitions(other_definitions)
       in copies end
     | Read_too_long() => _read_finding(out, other_path, 0, other_path_len, Read_too_long())
     | Read_failed() => _read_finding(out, other_path, 0, other_path_len, Read_failed())): int
  val () = $A.drop<byte>(other_frozen, other_view)
  val () = $A.free<byte>($A.thaw<byte>(other_frozen))
in found end

(* The copies in each .bats file of the directory directory[0, directory_len) but a test module:
   entries i and after *)
fun _copies_in_entries {dl,tl,yl:agz}{dn,tn,yn:pos}{path_start,path_stop:nat | path_start <= path_stop;
  path_stop <= dn; path_stop - path_start <= 4096}{len:nat | len <= tn}
  {directory_len:nat | directory_len <= yn; directory_len <= 8192}{count:nat}{entry_count:nat}
  {i:nat | i <= entry_count} .<entry_count - i>.
  (diff: !$A.borrow(byte, dl, dn), path_start: int path_start, path_stop: int path_stop,
   text: !$A.borrow(byte, tl, tn), changed: !definitions(len, count),
   directory: !$A.borrow(byte, yl, yn), directory_len: int directory_len,
   entries: !$F.entries(entry_count), entry_count: int entry_count, i: int i, out: !$B.sized_rope): int =
  if i >= entry_count then 0
  else let
    val name = $A.alloc<byte>(1024)
    val name_len = $F.entries_name(entries, i, name, 1024)
    val @(name_frozen, name_view) = $A.freeze<byte>(name)
    var other : $B.builder(0) = $B.create()
    val () = put_range(directory, 0, directory_len, other)
    val () = $B.put_char(other, 47)
    val () = put_range(name_view, 0, name_len, other)
    val checked = _ends_with(name_view, 0, name_len, ".bats") && ~is_test_module(name_view, 0, name_len)
    val () = $A.drop<byte>(name_frozen, name_view)
    val () = $A.free<byte>($A.thaw<byte>(name_frozen))
    val @(other_array, other_len) = $B.to_arr(other)
    val @(other_frozen, other_view) = $A.freeze<byte>(other_array)
    val found =
      (if checked then _copies_in_file(diff, path_start, path_stop, text, changed, other_view, other_len, out)
       else 0): int
    val () = $A.drop<byte>(other_frozen, other_view)
    val () = $A.free<byte>($A.thaw<byte>(other_frozen))
  in found + _copies_in_entries(diff, path_start, path_stop, text, changed, directory, directory_len,
    entries, entry_count, i + 1, out) end

(* The copies in the directory package[0, package_len) followed by the text below: nothing when
   it is not there; a finding when it cannot be listed *)
fn _copies_in_directory {dl,tl,kl:agz}{dn,tn,kn:pos}{path_start,path_stop:nat | path_start <= path_stop;
  path_stop <= dn; path_stop - path_start <= 4096}{len:nat | len <= tn}
  {package_len:nat | package_len <= kn; package_len <= 4096}{count:nat}{below_len:nat | below_len <= 16}
  (diff: !$A.borrow(byte, dl, dn), path_start: int path_start, path_stop: int path_stop,
   text: !$A.borrow(byte, tl, tn), changed: !definitions(len, count),
   package: !$A.borrow(byte, kl, kn), package_len: int package_len, below: string below_len,
   out: !$B.sized_rope): int = let
  var directory : $B.builder(0) = $B.create()
  val () = put_range(package, 0, package_len, directory)
  val () = $B.bput(directory, below)
  val @(directory_array, directory_len) = $B.to_arr(directory)
  val @(directory_frozen, directory_view) = $A.freeze<byte>(directory_array)
  val found =
    (if ~$F.file_exists(directory_view, 524288) then 0
     else
       (case+ list_directory(directory_view, directory_len) of
        | ~$R.ok(entries) => let
            val copies = _copies_in_entries(diff, path_start, path_stop, text, changed, directory_view,
              directory_len, entries, $F.entries_count(entries), 0, out)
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
  val @(kind, start, token_stop) = next_token(text, stop, i)
in
  if start >= token_stop then false
  else
    (case+ kind of
     | Token_string() =>
       if _first_letter(text, token_stop, start + 1) < token_stop then true
       else _has_words(text, stop, token_stop)
     | Token_name() => _has_words(text, stop, token_stop)
     | Token_number() => _has_words(text, stop, token_stop)
     | Token_char() => _has_words(text, stop, token_stop)
     | Token_symbol() => _has_words(text, stop, token_stop)
     | Token_none() => false)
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
  val @(kind, start, stop) = next_token(text, body_stop, i)
in
  if start >= stop then $B.sized_rope_copy(out, text, copied, len)
  else
    (case+ kind of
     | Token_string() => let
         val letter = _first_letter(text, stop, start + 1)
       in
         if letter >= stop then _put_words_changed(text, len, body_stop, stop, copied, out)
         else let
           val () = $B.sized_rope_copy(out, text, copied, letter)
           val () = $B.sized_rope_put(out, _other_case(byte2int0($A.read<byte>(text, letter))))
         in _put_words_changed(text, len, body_stop, stop, letter + 1, out) end
       end
     | Token_name() => _put_words_changed(text, len, body_stop, stop, copied, out)
     | Token_number() => _put_words_changed(text, len, body_stop, stop, copied, out)
     | Token_char() => _put_words_changed(text, len, body_stop, stop, copied, out)
     | Token_symbol() => _put_words_changed(text, len, body_stop, stop, copied, out)
     | Token_none() => $B.sized_rope_copy(out, text, copied, len))
end

(* The file text[0, len) with the arm whose body is text[body_start, body_stop) changed so *)
fn _mutant {l:agz}{n:pos}{len:nat | len <= n}{body_start,body_stop:nat | body_start <= body_stop;
  body_stop <= len}
  (text: !$A.borrow(byte, l, n), len: int len, body_start: int body_start, body_stop: int body_stop,
   kind: mutant_kind): $B.sized_rope = let
  val out = $B.sized_rope_create()
in
  case+ kind of
  | Words_mutant() => let
      val () = _put_words_changed(text, len, body_stop, body_start, 0, out)
    in out end
  | Stop_mutant() => let
      val () = $B.sized_rope_copy(out, text, 0, body_start)
      val () = $B.sized_rope_bput(out, "(let val () = exit_void(97) in ")
      val () = $B.sized_rope_copy(out, text, body_start, body_stop)
      val () = $B.sized_rope_bput(out, " end)")
      val () = $B.sized_rope_copy(out, text, body_stop, len)
    in out end
end

(* How a run is judged: it passed, it failed (an exit status other than 0, or a signal), or it
   could not be judged (it was not started, its wait failed, ...: its line is on standard error) *)
datatype verdict =
  | Passed
  | Failed
  | Not_judged

fn _not_judged {program_len:nat} (program: string program_len, ending: run_end): verdict = let
  val line = $B.sized_rope_create()
  val () = put_run_end(program, ending, line)
  val () = print_rope_to(Standard_error(), line)
in Not_judged() end

fn _verdict_of {program_len:nat} (program: string program_len, ending: run_end): verdict =
  case+ ending of
  | Run_succeeded() => Passed()
  | Run_exited(_) => Failed()
  | Run_signaled(_) => Failed()
  | Run_not_started(_) => _not_judged(program, ending)
  | Run_wait_failed(_) => _not_judged(program, ending)
  | Run_wait_unexpected(_) => _not_judged(program, ending)
  | Run_directory_failed(_) => _not_judged(program, ending)

(* bats with the command and --repository repository[start, stop), in the package's directory *)
fn _bats {kl,rl:agz}{kn,rn:pos}{package_len:nat | package_len <= kn; package_len < 524288}
  {start,stop:nat | start <= stop; stop <= rn; stop - start <= 4096}{command_len:nat | command_len <= 4096}
  (package: !$A.borrow(byte, kl, kn), package_len: int package_len, command: string command_len,
   repository: !$A.borrow(byte, rl, rn), start: int start, stop: int stop): verdict =
  _verdict_of("bats", run_in_directory(package, 0, package_len, "bats",
    $L.list_vt_cons(text_argument(command),
    $L.list_vt_cons(text_argument("--repository"),
    $L.list_vt_cons(range_argument("", repository, start, stop), $L.list_vt_nil())))))

(* The script of the package's directory at the path script (from it), with the repository, when
   it is there; Passed when it is not *)
fn _script {kl,rl:agz}{kn,rn:pos}{package_len:nat | package_len <= kn; package_len <= 4096}
  {start,stop:nat | start <= stop; stop <= rn; stop - start <= 4096}{script_len:nat | script_len <= 64}
  (package: !$A.borrow(byte, kl, kn), package_len: int package_len, script: string script_len,
   repository: !$A.borrow(byte, rl, rn), start: int start, stop: int stop): verdict = let
  var path : $B.builder(0) = $B.create()
  val () = put_range(package, 0, package_len, path)
  val () = $B.put_char(path, 47)
  val () = $B.bput(path, script)
  val @(path_array, _) = $B.to_arr(path)
  val @(path_frozen, path_view) = $A.freeze<byte>(path_array)
  val there = $F.file_exists(path_view, 524288)
  val () = $A.drop<byte>(path_frozen, path_view)
  val () = $A.free<byte>($A.thaw<byte>(path_frozen))
in
  if there then
    _verdict_of(script, run_in_directory(package, 0, package_len, script,
      $L.list_vt_cons(range_argument("", repository, start, stop), $L.list_vt_nil())))
  else Passed()
end

(* The package's tests: bats test, then tests/static/run.sh and tests/dynamic/run.sh when they are
   there, each run when the one before passed *)
fn _tests {kl,rl:agz}{kn,rn:pos}{package_len:nat | package_len <= kn; package_len <= 4096}
  {start,stop:nat | start <= stop; stop <= rn; stop - start <= 4096}
  (package: !$A.borrow(byte, kl, kn), package_len: int package_len,
   repository: !$A.borrow(byte, rl, rn), start: int start, stop: int stop): verdict =
  case+ _bats(package, package_len, "test", repository, start, stop) of
  | Passed() =>
    (case+ _script(package, package_len, "tests/static/run.sh", repository, start, stop) of
     | Passed() => _script(package, package_len, "tests/dynamic/run.sh", repository, start, stop)
     | Failed() => Failed()
     | Not_judged() => Not_judged())
  | Failed() => Failed()
  | Not_judged() => Not_judged()

(* How a change of an arm ended: the tests failed (caught), the tests passed (survived), it did not
   build, or the check stops (a run could not be judged, or the file could not be written or put
   back: said already) *)
datatype attempt =
  | Attempt_caught
  | Attempt_survived
  | Attempt_not_built
  | Attempt_stops

(* What follows the change's build *)
fn _after_build {kl,rl:agz}{kn,rn:pos}{package_len:nat | package_len <= kn; package_len <= 4096}
  {start,stop:nat | start <= stop; stop <= rn; stop - start <= 4096}
  (built: verdict, package: !$A.borrow(byte, kl, kn), package_len: int package_len,
   repository: !$A.borrow(byte, rl, rn), start: int start, stop: int stop): attempt =
  case+ built of
  | Passed() =>
    (case+ _tests(package, package_len, repository, start, stop) of
     | Passed() => Attempt_survived()
     | Failed() => Attempt_caught()
     | Not_judged() => Attempt_stops())
  | Failed() => Attempt_not_built()
  | Not_judged() => Attempt_stops()

(* The change written over the file at file[0, file_len) (text[0, len) is what it holds), built
   and tested in the package's directory, and the file put back: how it ended; a file not
   written or not put back is a finding about diff[path_start, path_stop), appended to out *)
fn _attempt {dl,fl,tl,kl,rl:agz}{dn,file_size,tn,kn,rn:pos}{path_start,path_stop:nat | path_start <= path_stop;
  path_stop <= dn}{file_len:nat | file_len <= file_size; file_len < 524288}{len:nat | len <= tn}
  {package_len:nat | package_len <= kn; package_len <= 4096}
  {start,stop:nat | start <= stop; stop <= rn; stop - start <= 4096}
  (diff: !$A.borrow(byte, dl, dn), path_start: int path_start, path_stop: int path_stop,
   file: !$A.borrow(byte, fl, file_size), file_len: int file_len, text: !$A.borrow(byte, tl, tn), len: int len,
   change: $B.sized_rope, package: !$A.borrow(byte, kl, kn), package_len: int package_len,
   repository: !$A.borrow(byte, rl, rn), start: int start, stop: int stop, out: !$B.sized_rope): attempt = let
  val written = write_rope_file(file, file_len, change)
  val ended =
    (if written then _after_build(_bats(package, package_len, "check", repository, start, stop),
       package, package_len, repository, start, stop)
     else let
       val () = put_finding(out, diff, path_start, path_stop, Mutant_not_written())
     in Attempt_stops() end): attempt
  val original = $B.sized_rope_create()
  val () = $B.sized_rope_copy(original, text, 0, len)
in
  if write_rope_file(file, file_len, original) then ended
  else let
    val () = put_finding(out, diff, path_start, path_stop, File_not_restored())
  in Attempt_stops() end
end

(* What a change's end says, appended to out: how many findings, and whether the check goes on *)
fn _attempt_said {dl:agz}{dn:pos}{path_start,path_stop:nat | path_start <= path_stop; path_stop <= dn}
  (diff: !$A.borrow(byte, dl, dn), path_start: int path_start, path_stop: int path_stop, line: int,
   kind: mutant_kind, ended: attempt, out: !$B.sized_rope): @(int, bool) =
  case+ ended of
  | Attempt_caught() => let
      val () = $B.sized_rope_copy(out, diff, path_start, path_stop)
      val () = $B.sized_rope_bput(out, ":")
      val () = put_number(out, line)
      val () = $B.sized_rope_bput(out, ": caught, with the arm's handling ")
      val () = put_mutant_kind(out, kind)
      val () = $B.sized_rope_bput(out, "\n")
    in @(0, true) end
  | Attempt_survived() => let
      val () = put_finding(out, diff, path_start, path_stop, Mutant_survived(line, kind))
    in @(1, true) end
  | Attempt_not_built() => let
      val () = put_finding(out, diff, path_start, path_stop, Mutant_never_built(line))
    in @(1, true) end
  | Attempt_stops() => @(0, false)

(* The arm whose body is text[body_start, body_stop) judged: changed (its words when it has some,
   else a stop; a stop when its words do not build) and tested *)
fn _judge_arm {dl,fl,tl,kl,rl:agz}{dn,file_size,tn,kn,rn:pos}{path_start,path_stop:nat | path_start <= path_stop;
  path_stop <= dn}{file_len:nat | file_len <= file_size; file_len < 524288}{len:nat | len <= tn}
  {body_start,body_stop:nat | body_start <= body_stop; body_stop <= len}
  {package_len:nat | package_len <= kn; package_len <= 4096}
  {start,stop:nat | start <= stop; stop <= rn; stop - start <= 4096}
  (diff: !$A.borrow(byte, dl, dn), path_start: int path_start, path_stop: int path_stop,
   file: !$A.borrow(byte, fl, file_size), file_len: int file_len, text: !$A.borrow(byte, tl, tn), len: int len,
   line: int, body_start: int body_start, body_stop: int body_stop,
   package: !$A.borrow(byte, kl, kn), package_len: int package_len,
   repository: !$A.borrow(byte, rl, rn), start: int start, stop: int stop, out: !$B.sized_rope): @(int, bool) = let
  val first = (if _has_words(text, body_stop, body_start) then Words_mutant() else Stop_mutant()): mutant_kind
  val ended = _attempt(diff, path_start, path_stop, file, file_len, text, len,
    _mutant(text, len, body_start, body_stop, first), package, package_len, repository, start, stop, out)
in
  case+ ended of
  | Attempt_not_built() =>
    (case+ first of
     | Words_mutant() =>
       _attempt_said(diff, path_start, path_stop, line, Stop_mutant(),
         _attempt(diff, path_start, path_stop, file, file_len, text, len,
           _mutant(text, len, body_start, body_stop, Stop_mutant()), package, package_len, repository,
           start, stop, out), out)
     | Stop_mutant() => _attempt_said(diff, path_start, path_stop, line, first, ended, out))
  | Attempt_caught() => _attempt_said(diff, path_start, path_stop, line, first, ended, out)
  | Attempt_survived() => _attempt_said(diff, path_start, path_stop, line, first, ended, out)
  | Attempt_stops() => _attempt_said(diff, path_start, path_stop, line, first, ended, out)
end

fun _free_arms {len:nat}{count:nat} .<count>. (arms: arms(len, count)): void =
  case+ arms of
  | ~Arms_end() => ()
  | ~Arms_more(_, _, _, _, _, _, _, rest) => _free_arms(rest)

(* The package whose changed arms the check judged last: where its part of a path is in the diff
   (the part before src/), and whether its tests passed with no change *)
datavtype package_state(n:int) =
  | No_package(n)
  | {prefix_start,prefix_stop:nat | prefix_start <= prefix_stop; prefix_stop <= n}
    Package_seen(n) of (int prefix_start, int prefix_stop, bool)

(* The package built and tested with no change: whether it passed, and whether the check goes on;
   a failure is a finding about the package, appended to out *)
fn _baseline {kl,rl:agz}{kn,rn:pos}{package_len:nat | package_len <= kn; package_len <= 4096}
  {start,stop:nat | start <= stop; stop <= rn; stop - start <= 4096}
  (package: !$A.borrow(byte, kl, kn), package_len: int package_len,
   repository: !$A.borrow(byte, rl, rn), start: int start, stop: int stop, out: !$B.sized_rope)
  : @(bool, int, bool) =
  case+ _bats(package, package_len, "check", repository, start, stop) of
  | Passed() =>
    (case+ _tests(package, package_len, repository, start, stop) of
     | Passed() => @(true, 0, true)
     | Failed() => let
         val () = put_finding(out, package, 0, package_len, Package_tests_fail())
       in @(false, 1, true) end
     | Not_judged() => @(false, 0, false))
  | Failed() => let
      val () = put_finding(out, package, 0, package_len, Package_not_built())
    in @(false, 1, true) end
  | Not_judged() => @(false, 0, false)

(* Whether text[first, first + count) and text[second, second + count) are the same bytes, from i *)
fun _one_text_equal {l:agz}{n:pos}{first,second,count:nat | first + count <= n; second + count <= n}
  {i:nat | i <= count} .<count - i>.
  (text: !$A.borrow(byte, l, n), first: int first, second: int second, count: int count, i: int i): bool =
  if i >= count then true
  else if byte2int0($A.read<byte>(text, first + i)) <> byte2int0($A.read<byte>(text, second + i)) then false
  else _one_text_equal(text, first, second, count, i + 1)

(* Whether the package of the path whose prefix is diff[prefix_start, prefix_stop) was seen last,
   and whether it passed then *)
fn _seen {dl:agz}{dn:pos}{prefix_start,prefix_stop:nat | prefix_start <= prefix_stop; prefix_stop <= dn}
  (diff: !$A.borrow(byte, dl, dn), prefix_start: int prefix_start, prefix_stop: int prefix_stop,
   state: !package_state(dn)): @(bool, bool) =
  case+ state of
  | No_package() => @(false, false)
  | Package_seen(seen_start, seen_stop, passed) =>
    if seen_stop - seen_start <> prefix_stop - prefix_start then @(false, passed)
    else @(_one_text_equal(diff, seen_start, prefix_start, prefix_stop - prefix_start, 0), passed)

fn _state_free {n:int} (state: package_state(n)): void =
  case+ state of
  | ~No_package() => ()
  | ~Package_seen(_, _, _) => ()

(* The changed arms of matches of constructors judged, outside tests and proofs: how many
   findings, whether the check goes on, and the package state after *)
fun _mutate_arms {dl,fl,tl,kl,rl:agz}{dn,file_size,tn,kn,rn:pos}{section_stop:nat | section_stop <= dn}
  {section_start:nat | section_start <= section_stop}
  {path_start,path_stop:nat | path_start <= path_stop; path_stop <= dn}
  {prefix_start,prefix_stop:nat | prefix_start <= prefix_stop; prefix_stop <= dn}
  {file_len:nat | file_len <= file_size; file_len < 524288}{len:nat | len <= tn}
  {package_len:nat | package_len <= kn; package_len <= 4096}
  {start,stop:nat | start <= stop; stop <= rn; stop - start <= 4096}{count:nat} .<count>.
  (diff: !$A.borrow(byte, dl, dn), section_start: int section_start, section_stop: int section_stop,
   path_start: int path_start, path_stop: int path_stop, prefix_start: int prefix_start,
   prefix_stop: int prefix_stop, file: !$A.borrow(byte, fl, file_size), file_len: int file_len,
   text: !$A.borrow(byte, tl, tn), len: int len, arms: arms(len, count),
   package: !$A.borrow(byte, kl, kn), package_len: int package_len,
   repository: !$A.borrow(byte, rl, rn), start: int start, stop: int stop,
   state: package_state(dn), out: !$B.sized_rope): @(int, bool, package_state(dn)) =
  case+ arms of
  | ~Arms_end() => @(0, true, state)
  | ~Arms_more(pattern_start, _, body_start, body_stop, _, excluded, constructors, rest) =>
    if ~constructors || excluded
       || ~_lines_added(diff, section_stop, section_start, line_of(text, pattern_start), line_of(text, body_stop)) then
      _mutate_arms(diff, section_start, section_stop, path_start, path_stop, prefix_start, prefix_stop,
        file, file_len, text, len, rest, package, package_len, repository, start, stop, state, out)
    else let
      val @(seen, passed_before) = _seen(diff, prefix_start, prefix_stop, state)
      val @(passed, baseline_found, baseline_goes_on) =
        (if seen then @(passed_before, 0, true)
         else _baseline(package, package_len, repository, start, stop, out)): @(bool, int, bool)
      val () = _state_free(state)
      val next_state = Package_seen(prefix_start, prefix_stop, passed)
    in
      if ~baseline_goes_on then let
        val () = _free_arms(rest)
      in @(baseline_found, false, next_state) end
      else if ~passed then let
        val () = _free_arms(rest)
      in @(baseline_found, true, next_state) end
      else let
        val @(found, goes_on) = _judge_arm(diff, path_start, path_stop, file, file_len, text, len,
          line_of(text, pattern_start), body_start, body_stop, package, package_len, repository, start, stop, out)
      in
        if goes_on then let
          val @(more, still, after) = _mutate_arms(diff, section_start, section_stop, path_start,
            path_stop, prefix_start, prefix_stop, file, file_len, text, len, rest, package, package_len,
            repository, start, stop, next_state, out)
        in @(found + more, still, after) end
        else let
          val () = _free_arms(rest)
        in @(found, false, next_state) end
      end
    end

(* ============================================================
   The checks over the files of the diff
   ============================================================ *)

(* A check of review *)
#pub datatype review_check =
  | Check_matches
  | Check_copies
  | Check_mutants

(* The check of the file at diff[path_start, path_stop), whose hunks are in diff[section_start,
   section_stop) and whose text is text[0, len): how many findings, whether the check goes on, and
   the package state after *)
fn _check_text {dl,tl,rl:agz}{dn,tn,rn:pos}{section_stop:nat | section_stop <= dn}
  {section_start:nat | section_start <= section_stop}
  {path_start,path_stop:nat | path_start <= path_stop; path_stop <= dn; path_stop - path_start <= 4096}
  {len:nat | len <= tn}{start,stop:nat | start <= stop; stop <= rn; stop - start <= 4096}
  (check: review_check, diff: !$A.borrow(byte, dl, dn), section_start: int section_start,
   section_stop: int section_stop, path_start: int path_start, path_stop: int path_stop,
   text: !$A.borrow(byte, tl, tn), len: int len, repository: !$A.borrow(byte, rl, rn),
   start: int start, stop: int stop, state: package_state(dn), out: !$B.sized_rope)
  : @(int, bool, package_state(dn)) =
  case+ check of
  | Check_matches() =>
    @(_default_arms(diff, section_start, section_stop, path_start, path_stop, text, arms_of(text, len), out),
      true, state)
  | Check_copies() =>
    if is_test_module(diff, path_start, path_stop) then @(0, true, state)
    else let
      val changed = _changed_definitions(diff, section_start, section_stop, text,
        definitions_of(text, len), Definitions_end())
      var package_part : $B.builder(0) = $B.create()
      val () = put_range(diff, path_start, _source_start(diff, path_start, path_stop, path_start), package_part)
      val @(prefix_array, prefix_len) = $B.to_arr(package_part)
      val @(prefix_frozen, prefix_view) = $A.freeze<byte>(prefix_array)
      val in_source = _copies_in_directory(diff, path_start, path_stop, text, changed, prefix_view,
        prefix_len, "src", out)
      val in_binaries = _copies_in_directory(diff, path_start, path_stop, text, changed, prefix_view,
        prefix_len, "src/bin", out)
      val () = $A.drop<byte>(prefix_frozen, prefix_view)
      val () = $A.free<byte>($A.thaw<byte>(prefix_frozen))
      val () = _free_definitions(changed)
    in @(in_source + in_binaries, true, state) end
  | Check_mutants() =>
    if is_test_module(diff, path_start, path_stop) then @(0, true, state)
    else let
      var package : $B.builder(0) = $B.create()
      val () = _put_package(diff, path_start, path_stop, package)
      val @(package_array, package_len) = $B.to_arr(package)
      val @(package_frozen, package_view) = $A.freeze<byte>(package_array)
      var file : $B.builder(0) = $B.create()
      val () = put_range(diff, path_start, path_stop, file)
      val @(file_array, file_len) = $B.to_arr(file)
      val @(file_frozen, file_view) = $A.freeze<byte>(file_array)
      val result = _mutate_arms(diff, section_start, section_stop, path_start, path_stop, path_start,
        _source_start(diff, path_start, path_stop, path_start), file_view, file_len, text, len,
        arms_of(text, len), package_view, package_len, repository, start, stop, state, out)
      val () = $A.drop<byte>(file_frozen, file_view)
      val () = $A.free<byte>($A.thaw<byte>(file_frozen))
      val () = $A.drop<byte>(package_frozen, package_view)
      val () = $A.free<byte>($A.thaw<byte>(package_frozen))
    in result end

fn _check_file {dl,rl:agz}{dn,rn:pos}{section_stop:nat | section_stop <= dn}
  {section_start:nat | section_start <= section_stop}
  {path_start,path_stop:nat | path_start <= path_stop; path_stop <= dn; path_stop - path_start <= 4096}
  {start,stop:nat | start <= stop; stop <= rn; stop - start <= 4096}
  (check: review_check, diff: !$A.borrow(byte, dl, dn), section_start: int section_start,
   section_stop: int section_stop, path_start: int path_start, path_stop: int path_stop,
   repository: !$A.borrow(byte, rl, rn), start: int start, stop: int stop, state: package_state(dn),
   out: !$B.sized_rope): @(int, bool, package_state(dn)) = let
  val @(ended, text_array, len) = _read_path(diff, path_start, path_stop)
  val @(text_frozen, text_view) = $A.freeze<byte>(text_array)
  val result =
    (case+ ended of
     | Read_whole() =>
       _check_text(check, diff, section_start, section_stop, path_start, path_stop, text_view, len,
         repository, start, stop, state, out)
     | Read_too_long() => @(_read_finding(out, diff, path_start, path_stop, Read_too_long()), true, state)
     | Read_failed() => @(_read_finding(out, diff, path_start, path_stop, Read_failed()), true, state))
    : @(int, bool, package_state(dn))
  val () = $A.drop<byte>(text_frozen, text_view)
  val () = $A.free<byte>($A.thaw<byte>(text_frozen))
in result end

fun _files {dl,rl:agz}{dn,rn:pos}{limit:nat | limit <= dn}{i:nat | i <= limit}
  {start,stop:nat | start <= stop; stop <= rn; stop - start <= 4096} .<limit - i>.
  (check: review_check, diff: !$A.borrow(byte, dl, dn), limit: int limit, i: int i,
   repository: !$A.borrow(byte, rl, rn), start: int start, stop: int stop, state: package_state(dn),
   out: !$B.sized_rope): @(int, bool) = let
  val section_start = _file_start(diff, limit, i)
in
  if section_start >= limit then let val () = _state_free(state) in @(0, true) end
  else let
    val section_stop = _file_start(diff, limit, _next_line(diff, limit, section_start))
    val @(path_start, path_stop) = _path_span(diff, section_stop, section_start)
  in
    if path_stop - path_start > 4096 then _files(check, diff, limit, section_stop, repository, start, stop, state, out)
    else if ~is_source_path(diff, path_start, path_stop) then
      _files(check, diff, limit, section_stop, repository, start, stop, state, out)
    else let
      val @(found, goes_on, next_state) = _check_file(check, diff, section_start, section_stop,
        path_start, path_stop, repository, start, stop, state, out)
    in
      if goes_on then let
        val @(more, still) = _files(check, diff, limit, section_stop, repository, start, stop, next_state, out)
      in @(found + more, still) end
      else let val () = _state_free(next_state) in @(found, false) end
    end
  end
end

(* The check over the files of the changes diff[0, limit), with the package repository
   repository[start, stop) (mutants' bats --repository): how many findings, appended to out, and
   whether it ran to the end (a run that could not be judged, or a file not written or put back,
   stops it; said on standard error or in out) *)
#pub fn review {dl,rl:agz}{dn,rn:pos}{limit:nat | limit <= dn}
  {start,stop:nat | start <= stop; stop <= rn; stop - start <= 4096}
  (check: review_check, diff: !$A.borrow(byte, dl, dn), limit: int limit,
   repository: !$A.borrow(byte, rl, rn), start: int start, stop: int stop, out: !$B.sized_rope): @(int, bool)

implement review (check, diff, limit, repository, start, stop, out) =
  _files(check, diff, limit, 0, repository, start, stop, No_package(), out)
