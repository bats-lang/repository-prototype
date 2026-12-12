(* input_overlap_tests -- the tests of input-overlap (bats-lang/repository-prototype#544), run by
   `bats test` in tools/input-overlap. Each case gives the text of a file in the base, the head and the
   old checkout and the number of inputs removed wrongly. Keyword: input-overlap tests.

   The cases of old-commit (#1059, keyword: input-overlap cycle tests) run the package's own
   gh_stand_in (dist/debug/gh_stand_in, so after `bats build`, as tools-test.yml runs them) in gh's
   place, at a fixed time, and judge the status and the file written. *)

#include "share/atspre_staload.hats"

#use array as A
#use builder as B
#use process as P

staload "cycle.sats"
staload "inputs.sats"
staload "overlap.sats"
staload "support.sats"

fn _text {text_len:nat | text_len < 4096} (text: string text_len)
  : @([m:agz] $A.arr(byte, m, $B.BUILDER_CAP), [k:nat | k <= $B.BUILDER_CAP] int k) = let
  var builder : $B.builder(0) = $B.create()
  val () = $B.bput(builder, text)
in $B.to_arr(builder) end

(* Whether the inputs removed from base to head, given old, are that many (the kind is the file's) *)
fn _removed_is {base_len,head_len,old_len:nat | base_len < 4096; head_len < 4096; old_len < 4096}
  (kind: file_kind, base: string base_len, head: string head_len, old: string old_len, expected: int): bool = let
  val @(base_array, base_used) = _text(base)
  val @(head_array, head_used) = _text(head)
  val @(old_array, old_used) = _text(old)
  val @(path_array, path_used) = _text("fixture.yml")
  val @(base_frozen, base_view) = $A.freeze<byte>(base_array)
  val @(head_frozen, head_view) = $A.freeze<byte>(head_array)
  val @(old_frozen, old_view) = $A.freeze<byte>(old_array)
  val @(path_frozen, path_view) = $A.freeze<byte>(path_array)
  val got = removed_inputs(base_view, base_used, head_view, head_used, old_view, old_used, kind,
    path_view, 0, path_used)
  val () = $A.drop<byte>(base_frozen, base_view)
  val () = $A.free<byte>($A.thaw<byte>(base_frozen))
  val () = $A.drop<byte>(head_frozen, head_view)
  val () = $A.free<byte>($A.thaw<byte>(head_frozen))
  val () = $A.drop<byte>(old_frozen, old_view)
  val () = $A.free<byte>($A.thaw<byte>(old_frozen))
  val () = $A.drop<byte>(path_frozen, path_view)
  val () = $A.free<byte>($A.thaw<byte>(path_frozen))
in got = expected end

fn _kind_is_action {path_len:nat | path_len < 4096} (path: string path_len): bool = let
  val @(array, used) = _text(path)
  val @(frozen, view) = $A.freeze<byte>(array)
  val kind = file_kind_of(view, 0, used)
  val answer = (case+ kind of | Action_file() => true | _ => false): bool
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in answer end

fn _kind_is_workflow {path_len:nat | path_len < 4096} (path: string path_len): bool = let
  val @(array, used) = _text(path)
  val @(frozen, view) = $A.freeze<byte>(array)
  val kind = file_kind_of(view, 0, used)
  val answer = (case+ kind of | Workflow_file() => true | _ => false): bool
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in answer end

fn _action_both (): string 161 = "name: setup\ninputs:\n  node-version:\n    description: The Node version\n    required: false\n  other:\n    description: Another\nruns:\n  using: composite\n  steps: []\n"

(* put_cycle_before of now appends text when appended is true, and nothing (text "") when false *)
fn _cycle_is {text_len:nat | text_len <= 20} (now: llint, appended: bool, text: string text_len): bool = let
  var out : $B.builder(0) = $B.create()
  val did = put_cycle_before(now, out)
  val @(array, used) = $B.to_arr(out)
  val @(frozen, view) = $A.freeze<byte>(array)
  val same = span_is(view, 0, used, text)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in
  same && (if appended then did else not(did))
end

(* The file old-commit writes in the tests *)
fn _output_path (): @([l:agz] $A.arr(byte, l, $B.BUILDER_CAP), [k:nat | k < 4096] int k) = let
  var path : $B.builder(0) = $B.create()
  val () = $B.bput(path, "build/old-commit-output.txt")
  val @(array, used) = $B.to_arr(path)
in @(array, used) end

fun _copy_from {l,m:agz}{n:pos}{used:nat | used <= n; used <= 4096}{i:nat | i <= used} .<used - i>.
  (from: !$A.borrow(byte, l, n), used: int used, into: !$A.arr(byte, m, 4096), i: int i): void =
  if i >= used then ()
  else let
    val () = $A.set<byte>(into, i, $A.read<byte>(from, i))
  in _copy_from(from, used, into, i + 1) end

(* old_commit_at for bats-lang/example and the base, with the stand-in gh, at the clock's reading,
   into an empty file: whether its status is want and the file then holds text. A failing case
   prints what it saw. *)
fn _old_commit_read {base_len,text_len:nat | base_len <= 40; text_len < 100}
  (base: string base_len, reading: $P.wall_reading, want: int, text: string text_len): bool = let
  val base_length = g1u2i(string1_length(base))
  var arguments : $B.builder(0) = $B.create()
  val () = $B.bput(arguments, "bats-lang/example")
  val () = $B.put_byte(arguments, 0)
  val () = $B.bput(arguments, base)
  val () = $B.put_byte(arguments, 0)
  val () = $B.bput(arguments, "build/old-commit-output.txt")
  val @(built, used) = $B.to_arr(arguments)
  val @(built_frozen, built_view) = $A.freeze<byte>(built)
  val copy = $A.alloc<byte>(4096)
  val () = _copy_from(built_view, used, copy, 0)
  val () = $A.drop<byte>(built_frozen, built_view)
  val () = $A.free<byte>($A.thaw<byte>(built_frozen))
  val @(frozen, view) = $A.freeze<byte>(copy)
  val @(path_array, path_len) = _output_path()
  val @(path_frozen, path_view) = $A.freeze<byte>(path_array)
  val emptied = write_rope_new_file(path_view, path_len, $B.sized_rope_create())
  val status = old_commit_at("dist/debug/gh_stand_in", view, 0, 17, 18, 18 + base_length,
    19 + base_length, used, reading)
  var written : $B.builder(0) = $B.create()
  val @(ended, _) = read_file(path_view, path_len, written)
  val @(written_array, written_len) = $B.to_arr(written)
  val @(written_frozen, written_view) = $A.freeze<byte>(written_array)
  val whole = (case+ ended of | Read_whole() => true | Read_too_long() => false | Read_failed() => false): bool
  val good = emptied && whole && status = want && span_is(written_view, 0, written_len, text)
  val () =
    if good then ()
    else let
      val () = println! ("FAIL old-commit of ", base, ": status ", status, " (wanted ", want,
        "), emptied first: ", emptied, ", read whole: ", whole, ", the file holds:")
      val () = print_range(written_view, 0, written_len)
    in println! ("(wanted: ", text, ")") end
  val () = $A.drop<byte>(written_frozen, written_view)
  val () = $A.free<byte>($A.thaw<byte>(written_frozen))
  val () = $A.drop<byte>(path_frozen, path_view)
  val () = $A.free<byte>($A.thaw<byte>(path_frozen))
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in good end

(* _old_commit_read at 2026-12-10T10:00:00Z *)
fn _old_commit_is {base_len,text_len:nat | base_len <= 40; text_len < 100}
  (base: string base_len, want: int, text: string text_len): bool =
  _old_commit_read(base, $P.wall_at(1796896800LL, 0), want, text)

(* The words put_old_commit_failure gives the failure are text *)
fn _failure_says {text_len:nat | text_len <= 160} (failure: old_commit_failure, text: string text_len): bool = let
  var out : $B.builder(0) = $B.create()
  val () = put_old_commit_failure(failure, out)
  val @(array, used) = $B.to_arr(out)
  val @(frozen, view) = $A.freeze<byte>(array)
  val same = span_is(view, 0, used, text)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in same end

$UNITTEST.run begin

(* the kinds of path the check reads *)
fn test_kinds_of_path (): bool =
  _kind_is_action("action.yml") && _kind_is_action("action.yaml")
  && _kind_is_action(".github/actions/setup/action.yml") && _kind_is_action("e2e-setup/action.yaml")
  && _kind_is_workflow(".github/workflows/check.yml") && _kind_is_workflow(".github/workflows/x.yaml")
  && not(_kind_is_action("src/reaction.yml")) && not(_kind_is_workflow("src/check.yml"))
  && not(_kind_is_workflow(".github/workflows/readme.md")) && not(_kind_is_action("README.md"))

(* an input removed from an action, with nothing before it, is refused *)
fn test_action_input_removed (): bool =
  _removed_is(Action_file(), "inputs:\n  node-version:\n    description: v\n  other:\n    description: o\nruns:\n  using: composite\n",
    "inputs:\n  other:\n    description: o\nruns:\n  using: composite\n",
    "inputs:\n  node-version:\n    description: v\n  other:\n    description: o\nruns:\n  using: composite\n", 1)

(* the pwa#136 change: node-version replaced by node-version-file, a rename, is a removal *)
fn test_action_input_renamed (): bool =
  _removed_is(Action_file(), "inputs:\n  node-version:\n    description: v\n",
    "inputs:\n  node-version-file:\n    description: f\n",
    "inputs:\n  node-version:\n    description: v\n", 1)

(* every input removed: the head file has none or is not there *)
fn test_action_removed_whole (): bool =
  _removed_is(Action_file(), "inputs:\n  a:\n    description: x\n  b:\n    description: y\n", "", "inputs:\n  a:\n    description: x\n", 2)

(* inputs kept, added, reordered or changed in their properties are not removed *)
fn test_action_input_kept_or_added (): bool =
  _removed_is(Action_file(), _action_both(), _action_both(), _action_both(), 0)
  && _removed_is(Action_file(), "inputs:\n  a:\n    description: x\n",
       "inputs:\n  b:\n    description: y\n  a:\n    description: changed\n    default: z\n", "", 0)
  && _removed_is(Action_file(), "", "inputs:\n  a:\n    description: x\n", "", 0)

(* an input the default branch had marked deprecated a cycle ago may go; one marked less than a cycle ago may not *)
fn test_action_deprecated_input_removal (): bool =
  _removed_is(Action_file(), "inputs:\n  a:\n    description: Deprecated: use b\n  b:\n    description: x\n",
    "inputs:\n  b:\n    description: x\n",
    "inputs:\n  a:\n    description: Deprecated: use b\n  b:\n    description: x\n", 0)
  && _removed_is(Action_file(), "inputs:\n  a:\n    description: Deprecated: use b\n  b:\n    description: x\n",
       "inputs:\n  b:\n    description: x\n",
       "inputs:\n  a:\n    description: x\n  b:\n    description: x\n", 1)
  && _removed_is(Action_file(), "inputs:\n  a:\n    description: \"Deprecated: use b\"\n",
       "", "inputs:\n  a:\n    description: 'Deprecated: use b'\n", 0)
  && _removed_is(Action_file(), "inputs:\n  a:\n    deprecationMessage: use b\n    description: x\n",
       "", "inputs:\n  a:\n    description: x\n    deprecationMessage: use b\n", 0)
  && _removed_is(Action_file(), "inputs:\n  a:\n    description: x\n", "", "inputs:\n  a:\n    description: A Deprecated word later\n", 1)

(* a reusable workflow: the inputs of workflow_call are read, not those of workflow_dispatch or of a job *)
fn test_workflow_inputs (): bool =
  _removed_is(Workflow_file(),
    "name: w\non:\n  workflow_call:\n    inputs:\n      tools-ref:\n        type: string\n      other:\n        type: string\njobs:\n  j:\n    runs-on: x\n",
    "name: w\non:\n  workflow_call:\n    inputs:\n      other:\n        type: string\njobs:\n  j:\n    runs-on: x\n",
    "name: w\non:\n  workflow_call:\n    inputs:\n      tools-ref:\n        type: string\n      other:\n        type: string\n", 1)
  && _removed_is(Workflow_file(),
       "on:\n  workflow_dispatch:\n    inputs:\n      refusal:\n        type: string\n  workflow_call:\n    inputs:\n      kept:\n        type: string\n",
       "on:\n  workflow_dispatch:\n  workflow_call:\n    inputs:\n      kept:\n        type: string\n",
       "", 0)
  && _removed_is(Workflow_file(),
       "on:\n  push:\n    branches: [main]\njobs:\n  j:\n    with:\n      inputs:\n        a: b\n",
       "on:\n  push:\n    branches: [main]\n", "", 0)
  && _removed_is(Workflow_file(),
       "on:\n  workflow_call:\n    inputs:\n      a:\n        description: Deprecated, use b\n        type: string\n    secrets:\n      token:\n        required: true\n",
       "on:\n  workflow_call:\n    secrets:\n      token:\n        required: true\n",
       "on:\n  workflow_call:\n    inputs:\n      a:\n        description: Deprecated, use b\n        type: string\n", 0)

(* quoted keys, comments and blank lines between inputs *)
fn test_forms_of_keys (): bool =
  _removed_is(Workflow_file(),
    "on:\n  workflow_call:\n    inputs:\n      # first\n      \"quoted\":\n        type: string\n\n      'single':\n        type: string\n",
    "on:\n  workflow_call:\n    inputs:\n      single:\n        type: string\n", "", 1)
  && _removed_is(Action_file(), "inputs:\n  a-b_c:\n    description: x\n  d.e:\n    description: y\n",
       "inputs:\n  a-b_c:\n    description: x\n  d.e:\n    description: y\n", "", 0)

(* the time one relock cycle before now, as gh's until= takes it: the leap days of 2000 and 2024,
   the last second of a year, a time past 2038 (more seconds than an int holds) and the last
   second of 9999; before 1970 and from 10000 on nothing *)
fn test_cycle_before (): bool =
  _cycle_is(86400LL, true, "1970-01-01T00:00:00Z")
  && _cycle_is(951868800LL, true, "2000-02-29T00:00:00Z")
  && _cycle_is(1709296496LL, true, "2024-02-29T12:34:56Z")
  && _cycle_is(1796896800LL, true, "2026-12-09T10:00:00Z")
  && _cycle_is(1798847999LL, true, "2026-12-31T23:59:59Z")
  && _cycle_is(4102531200LL, true, "2100-01-01T00:00:00Z")
  && _cycle_is(253402387199LL, true, "9999-12-31T23:59:59Z")
  && _cycle_is(253402387200LL, false, "")
  && _cycle_is(86399LL, false, "")

(* a commit found one cycle before: its sha is the output *)
fn test_old_commit_found (): bool =
  _old_commit_is("1111111111111111111111111111111111111111", 0, "sha=0123456789abcdef0123456789abcdef01234567\n")

(* none, the base's history younger than a cycle: the output is empty *)
fn test_old_commit_none (): bool =
  _old_commit_is("2222222222222222222222222222222222222222", 0, "sha=\n")

(* refused, nothing written: an answer that is no sha, a gh that failed (the stand-in refuses a
   base it does not know), a base that is no sha (gh is not run), a clock that failed and one
   that answered nanoseconds outside a second; and the words of each failure *)
fn test_old_commit_refused (): bool =
  _old_commit_is("3333333333333333333333333333333333333333", 1, "")
  && _old_commit_is("4444444444444444444444444444444444444444", 1, "")
  && _old_commit_is("111111111111111111111111111111111111111", 1, "")
  && _old_commit_read("1111111111111111111111111111111111111111", $P.wall_failed(5), 1, "")
  && _old_commit_read("1111111111111111111111111111111111111111", $P.wall_unexpected(1796896800LL, 1000000000LL), 1, "")
  && _failure_says(Old_commit_bad_arguments(),
       "input-overlap: old-commit takes a repository (owner/name) and the base's sha of 40 hex digits")
  && _failure_says(Old_commit_time_out_of_range(),
       "input-overlap: the wall clock reads a time whose cycle before is not between 1970 and 9999")
  && _failure_says(Old_commit_run_failed(), "input-overlap: gh did not answer")
  && _failure_says(Old_commit_answer_too_long(), "input-overlap: gh answered more than the check reads")
  && _failure_says(Old_commit_not_one_sha(), "input-overlap: gh answered what is not one sha or nothing:")
  && _failure_says(Old_commit_not_written(), "input-overlap: the output file could not be written")
  && _failure_says(Old_commit_clock_failed(5), "input-overlap: the wall clock could not be read, errno 5")
  && _failure_says(Old_commit_clock_unexpected(),
       "input-overlap: the wall clock answered nanoseconds outside a second")

end
