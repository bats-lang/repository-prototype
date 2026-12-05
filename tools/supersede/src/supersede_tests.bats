(* supersede_tests -- the tests of supersede (bats-lang/repository-prototype#522), run by
   `bats test` in tools/supersede after `bats build`.

   Each case makes a directory build/supersede-tests/<case> with a stand-in `gh` (the package's
   own gh_stand_in binary, copied as bin/gh) and the lists of runs the stand-in answers
   (runs-queued.json, runs-in_progress.json), and runs the built dist/debug/supersede there with
   PATH starting at the stand-in's directory. The program's output, its exit status and the
   calls it makes to gh (gh-calls.txt) are what is judged. A case's directory is kept (`bats
   clean` removes build/), and a failing case prints what it saw. Keyword: supersede tests. *)

#include "share/atspre_staload.hats"

#use array as A
#use arith as AR
#use builder as B
#use env as E
#use list as L
#use process as P
#use result as R

staload "support.sats"

(* ============================================================
   A case's directory
   ============================================================ *)

(* A text of the case's directory, as written *)
fn _write_text {dir_len,file_len,content_len:nat | dir_len < 200; file_len < 200; content_len < 100000}
  (dir: string dir_len, file: string file_len, content: string content_len): void = let
  var text : $B.sized_rope = $B.sized_rope_create()
  val () = $B.sized_rope_bput(text, content)
  val _ = write_rope(join_path3(dir, "/", file), text)
in () end

(* A fresh dir: the stand-in gh in dir/bin, no lists. The old dir, if any, is removed first. *)
fn _fresh {dir_len:nat | dir_len < 200} (dir: string dir_len): void = let
  val _ = run_program("rm", args3(arg_text("-rf"), arg_text("--"), arg_text(dir)))
  val _ = run_program("mkdir", $L.list_vt_cons(arg_text("-p"), $L.list_vt_cons(arg_text("--"), args1(join_text2(dir, "/bin")))))
  val _ = run_program("cp", args2(arg_text("dist/debug/gh_stand_in"), join_text2(dir, "/bin/gh")))
in () end

(* The two lists of the case, queued and in progress *)
fn _lists {dir_len,queued_len,progress_len:nat | dir_len < 200; queued_len < 90000; progress_len < 90000}
  (dir: string dir_len, queued: string queued_len, progress: string progress_len): void = let
  val () = _write_text(dir, "runs-queued.json", queued)
  val () = _write_text(dir, "runs-in_progress.json", progress)
in () end

(* program (a path from the case's directory) in dir with the options, with the stand-in gh first on PATH: its exit status, its output in out *)
fn _run_in {dir_len,program_len:nat | dir_len < 200; program_len < 200}
  (dir: string dir_len, program: string program_len, options: $L.listv($P.arg_entry), out: !$B.builder(0) >> $B.builder_v): @(int, read_end) = let
  val cwd = $A.alloc<byte>(4096)
  val cwd_len = cwd_length(cwd)
  val @(cwd_frozen, cwd_view) = $A.freeze<byte>(cwd)
  var pname : $B.builder(0) = $B.create()
  val () = $B.bput(pname, "PATH")
  val @(variable_array, _) = $B.to_arr(pname)
  val old = $A.alloc<byte>(8192)
  val old_path_len = (case+ $E.get_cstr(variable_array, 524288, old, 8192) of | ~$R.some(k) => k | ~$R.none() => 0): [k:nat | k <= 8192] int k
  val () = $A.free<byte>(variable_array)
  val @(old_frozen, old_view) = $A.freeze<byte>(old)
  var path_entry : $B.builder(0) = $B.create()
  val () = $B.bput(path_entry, "PATH=")
  val () = put_range(cwd_view, 0, cwd_len, path_entry)
  val () = $B.bput(path_entry, "/")
  val () = $B.bput(path_entry, dir)
  val () = $B.bput(path_entry, "/bin:")
  val () = put_range(old_view, 0, old_path_len, path_entry)
  val @(path_entry_array, path_entry_len) = $B.to_arr(path_entry)
  val result = capture_with("env",
    $L.list_vt_cons(arg_text("env"), $L.list_vt_cons(arg_text("-C"), $L.list_vt_cons(arg_text(dir),
      $L.list_vt_cons(arg_text(program), options)))),
    args1(@(path_entry_array, path_entry_len)), out)
  val () = $A.drop<byte>(old_frozen, old_view)
  val () = $A.free<byte>($A.thaw<byte>(old_frozen))
  val () = $A.drop<byte>(cwd_frozen, cwd_view)
  val () = $A.free<byte>($A.thaw<byte>(cwd_frozen))
in result end

(* Runs supersede with the options and judges it: the exit status is want, the output holds the three texts and lacks the last. A failing case prints what it saw. *)
fn _judge {dir_len,first_len,second_len,third_len,absent_len:nat | dir_len < 200}
  (dir: string dir_len, options: $L.listv($P.arg_entry), want: int, first: string first_len, second: string second_len, third: string third_len, absent: string absent_len): bool = let
  var out : $B.builder(0) = $B.create()
  val @(status, ended) = _run_in(dir, "../../../dist/debug/supersede", options, out)
  val @(output_array, output_len) = $B.to_arr(out)
  val @(output_frozen, output_view) = $A.freeze<byte>(output_array)
  val whole = (case+ ended of | Read_whole() => true | Read_too_long() => false | Read_failed() => false): bool
  val good = whole && status = want && output_has(output_view, output_len, first) && output_has(output_view, output_len, second) && output_has(output_view, output_len, third) && output_lacks(output_view, output_len, absent): bool
  val () =
    if good then ()
    else let
      val () = println! ("FAIL ", dir, ": exit status ", status, " (wanted ", want, "), the output was read whole: ", whole)
      val () = println! ("  wanted: ", first, " | ", second, " | ", third, " | and lacking: ", absent)
      val () = println! ("  supersede's output:")
      val () = print_range(output_view, 0, output_len)
    in println! ("  (the case's directory ", dir, " is kept)") end
  val () = $A.drop<byte>(output_frozen, output_view)
  val () = $A.free<byte>($A.thaw<byte>(output_frozen))
in good end

(* The file file of the case's directory read into out *)
fn _read_file_of {dir_len,file_len:nat | dir_len < 200; file_len < 200}
  (dir: string dir_len, file: string file_len, out: !$B.builder(0) >> $B.builder_v): @(read_end, string) = let
  val @(path_array, path_len) = join_path3(dir, "/", file)
  val @(path_frozen, path_view) = $A.freeze<byte>(path_array)
  val read = read_file(path_view, path_len, out)
  val () = $A.drop<byte>(path_frozen, path_view)
  val () = $A.free<byte>($A.thaw<byte>(path_frozen))
in read end

(* Whether the file of the case's directory holds the first text and lacks the second (a file that is not there is empty) *)
fn _file_judge {dir_len,file_len,has_len,lacks_len:nat | dir_len < 200; file_len < 200}
  (dir: string dir_len, file: string file_len, has: string has_len, lacks: string lacks_len): bool = let
  var text : $B.builder(0) = $B.create()
  val @(ended, _) = _read_file_of(dir, file, text)
  val @(text_array, text_len) = $B.to_arr(text)
  val @(text_frozen, text_view) = $A.freeze<byte>(text_array)
  val read_ok = (case+ ended of | Read_whole() => true | Read_too_long() => false | Read_failed() => text_length(has) = 0): bool
  val good = read_ok && output_has(text_view, text_len, has) && output_lacks(text_view, text_len, lacks)
  val () =
    if good then ()
    else let
      val () = println! ("FAIL ", dir, "/", file, ": wanted it to hold: ", has, " | and lack: ", lacks)
      val () = println! ("  it was:")
    in print_range(text_view, 0, text_len) end
  val () = $A.drop<byte>(text_frozen, text_view)
  val () = $A.free<byte>($A.thaw<byte>(text_frozen))
in good end


(* ============================================================
   The cases
   ============================================================ *)

(* The requested group: the queue ref of pull request 7 and its commit (forty 2s) *)
fn _group (): $L.listv($P.arg_entry) =
  $L.list_vt_cons(arg_text("bats-lang/quire"), $L.list_vt_cons(arg_text("check.yml"),
  $L.list_vt_cons(arg_text("gh-readonly-queue/main/pr-7-2222222222222222222222222222222222222222"),
  args1(arg_text("2222222222222222222222222222222222222222")))))

(* One run of a list, as `gh run list --json databaseId,headBranch,headSha,status` answers *)
fn _put_run {id_len,branch_len,sha_len,status_len:nat | id_len < 30; branch_len < 200; sha_len < 60; status_len < 30}
  (out: !$B.sized_rope, first: bool, id: string id_len, branch: string branch_len, sha: string sha_len, status: string status_len): void = let
  val () = if first then () else $B.sized_rope_bput(out, ",")
  val () = $B.sized_rope_bput(out, "{\"databaseId\":")
  val () = $B.sized_rope_bput(out, id)
  val () = $B.sized_rope_bput(out, ",\"headBranch\":\"")
  val () = $B.sized_rope_bput(out, branch)
  val () = $B.sized_rope_bput(out, "\",\"headSha\":\"")
  val () = $B.sized_rope_bput(out, sha)
  val () = $B.sized_rope_bput(out, "\",\"status\":\"")
  val () = $B.sized_rope_bput(out, status)
  val () = $B.sized_rope_bput(out, "\"}")
in () end

fn _write_list {dir_len,file_len:nat | dir_len < 200; file_len < 200} (dir: string dir_len, file: string file_len, runs: $B.sized_rope): void = let
  val () = $B.sized_rope_bput(runs, "]")
  val _ = write_rope(join_path3(dir, "/", file), runs)
in () end

fn _start (): $B.sized_rope = let
  var out : $B.sized_rope = $B.sized_rope_create()
  val () = $B.sized_rope_bput(out, "[")
in out end

(* The branch of pull request 7 and 8, the commits (forty of one digit) and the group's own *)
macdef BRANCH7 = "gh-readonly-queue/main/pr-7-1111111111111111111111111111111111111111"
macdef GROUP7 = "gh-readonly-queue/main/pr-7-2222222222222222222222222222222222222222"
macdef BRANCH8 = "gh-readonly-queue/main/pr-8-3333333333333333333333333333333333333333"
macdef SHA1 = "1111111111111111111111111111111111111111"
macdef SHA2 = "2222222222222222222222222222222222222222"
macdef SHA3 = "3333333333333333333333333333333333333333"
macdef SHA4 = "4444444444444444444444444444444444444444"
macdef SHA5 = "5555555555555555555555555555555555555555"
macdef SHA6 = "6666666666666666666666666666666666666666"

$UNITTEST.run begin

(* No run has the group's commit: nothing is cancelled, and it says so *)
fn test_no_run_for_the_group (): bool = let
  val dir = "build/supersede-tests/no-group-run"
  val () = _fresh(dir)
  val () = _lists(dir, "[]", "[]")
  val said = _judge(dir, _group(), 0, "No check.yml run for the requested group 2222222222222222222222222222222222222222: nothing is cancelled", "", "", "Cancelled")
  val quiet = _file_judge(dir, "gh-calls.txt", "run list ", "run cancel")
in said && quiet end

(* The group's run is the only one: no superseded run *)
fn test_no_superseded_run (): bool = let
  val dir = "build/supersede-tests/none-superseded"
  val () = _fresh(dir)
  var queued = _start()
  val () = _put_run(queued, true, "300", GROUP7, SHA2, "queued")
  val () = _write_list(dir, "runs-queued.json", queued)
  val () = _write_text(dir, "runs-in_progress.json", "[]")
  val said = _judge(dir, _group(), 0, "No superseded run of pull request #7 (requested group run 300)", "", "", "Cancelled")
  val quiet = _file_judge(dir, "gh-calls.txt", "--status queued", "run cancel")
in said && quiet end

(* Older runs of the same pull request on another commit are cancelled, queued before in progress; never: another pull
   request's, the group's own commit, a newer run, a branch that is no queue ref, a run that is not live *)
fn test_cancels_the_superseded_runs (): bool = let
  val dir = "build/supersede-tests/cancels"
  val () = _fresh(dir)
  var queued = _start()
  val () = _put_run(queued, true, "100", BRANCH7, SHA1, "queued")
  val () = _put_run(queued, false, "120", BRANCH8, SHA3, "queued")
  val () = _put_run(queued, false, "200", GROUP7, SHA2, "queued")
  val () = _put_run(queued, false, "300", GROUP7, SHA2, "queued")
  val () = _put_run(queued, false, "400", BRANCH7, SHA4, "queued")
  val () = _put_run(queued, false, "110", "refs/heads/feature", SHA5, "queued")
  val () = _write_list(dir, "runs-queued.json", queued)
  var progress = _start()
  val () = _put_run(progress, true, "150", BRANCH7, SHA5, "in_progress")
  val () = _put_run(progress, false, "160", BRANCH7, SHA6, "completed")
  val () = _write_list(dir, "runs-in_progress.json", progress)
  val said = _judge(dir, _group(), 0, "Cancelled superseded run 100 of pull request #7 (requested group run 300)",
    "Cancelled superseded run 150 of pull request #7 (requested group run 300)", "", "run 120")
  val kept = _judge(dir, _group(), 0, "", "", "", "Cancelled superseded run 200")
  val kept_newer = _judge(dir, _group(), 0, "", "", "", "Cancelled superseded run 400")
  val kept_ref = _judge(dir, _group(), 0, "", "", "", "Cancelled superseded run 110")
  val kept_done = _judge(dir, _group(), 0, "", "", "", "Cancelled superseded run 160")
  val queued_first = _file_judge(dir, "gh-calls.txt", "run cancel 100 --repo bats-lang/quire\n", "run cancel 120")
  val progress_called = _file_judge(dir, "gh-calls.txt", "run cancel 150 --repo bats-lang/quire\n", "run cancel 160")
in said && kept && kept_newer && kept_ref && kept_done && queued_first && progress_called end

(* A cancel that fails (the run finished) is said and the others go on; the status is 0 *)
fn test_failed_cancel_is_not_an_error (): bool = let
  val dir = "build/supersede-tests/cancel-fails"
  val () = _fresh(dir)
  var queued = _start()
  val () = _put_run(queued, true, "100", BRANCH7, SHA1, "queued")
  val () = _put_run(queued, false, "300", GROUP7, SHA2, "queued")
  val () = _write_list(dir, "runs-queued.json", queued)
  var progress = _start()
  val () = _put_run(progress, true, "150", BRANCH7, SHA5, "in_progress")
  val () = _write_list(dir, "runs-in_progress.json", progress)
  val () = _write_text(dir, "cancel-fail-100", "")
in _judge(dir, _group(), 0, "Could not cancel run 100 (already finished?)",
    "Cancelled superseded run 150 of pull request #7 (requested group run 300)", "", "Cancelled superseded run 100") end

(* Run ids over 2^31 are compared as numbers and handed to gh as their digits (the ids of the runs of quire#729's comment) *)
fn test_large_ids (): bool = let
  val dir = "build/supersede-tests/large-ids"
  val () = _fresh(dir)
  var queued = _start()
  val () = _put_run(queued, true, "40365402990", BRANCH7, SHA1, "queued")
  val () = _put_run(queued, false, "40365406208", GROUP7, SHA2, "queued")
  val () = _put_run(queued, false, "40365406209", BRANCH7, SHA4, "queued")
  val () = _put_run(queued, false, "9999999999", BRANCH7, SHA5, "queued")
  val () = _write_list(dir, "runs-queued.json", queued)
  val () = _write_text(dir, "runs-in_progress.json", "[]")
  val said = _judge(dir, _group(), 0, "Cancelled superseded run 40365402990 of pull request #7 (requested group run 40365406208)",
    "Cancelled superseded run 9999999999 of pull request #7", "", "run 40365406209")
  val called = _file_judge(dir, "gh-calls.txt", "run cancel 40365402990 --repo bats-lang/quire\n", "run cancel 40365406209")
in said && called end

(* What is a queue ref of the pull request: the base may hold slashes; the number is the whole number; the sha is
   lowercase hexadecimal and not empty. Every other spelling is kept. *)
fn test_queue_ref_spellings (): bool = let
  val dir = "build/supersede-tests/spellings"
  val () = _fresh(dir)
  var queued = _start()
  val () = _put_run(queued, true, "300", GROUP7, SHA2, "queued")
  val () = _put_run(queued, false, "31", "gh-readonly-queue/main/pr-70-1111", SHA1, "queued")
  val () = _put_run(queued, false, "32", "gh-readonly-queue/main/pr-7", SHA1, "queued")
  val () = _put_run(queued, false, "33", "gh-readonly-queue//pr-7-1111", SHA1, "queued")
  val () = _put_run(queued, false, "34", "xgh-readonly-queue/main/pr-7-1111", SHA1, "queued")
  val () = _put_run(queued, false, "35", "gh-readonly-queue/main/pr-7-ABCD", SHA1, "queued")
  val () = _put_run(queued, false, "36", "gh-readonly-queue/main/pr-7x-1111", SHA1, "queued")
  val () = _put_run(queued, false, "37", "gh-readonly-queue/main/pr-7-", SHA1, "queued")
  val () = _put_run(queued, false, "38", "gh-readonly-queue/main/pr-7-11/11", SHA1, "queued")
  val () = _put_run(queued, false, "39", "gh-readonly-queue/main/pr-0000000007-1111", SHA1, "queued")
  val () = _put_run(queued, false, "29", "gh-readonly-queue/release/1.0/pr-7-abcdef0", SHA1, "queued")
  val () = _write_list(dir, "runs-queued.json", queued)
  val () = _write_text(dir, "runs-in_progress.json", "[]")
  val said = _judge(dir, _group(), 0, "Cancelled superseded run 29 of pull request #7 (requested group run 300)", "", "", "Cancelled superseded run 3")
  val called = _file_judge(dir, "gh-calls.txt", "run cancel 29 --repo bats-lang/quire\n", "run cancel 3")
in said && called end

(* A list that is not the runs, or gh failing, is a failure (status 1) and cancels nothing *)
fn test_failures_cancel_nothing (): bool = let
  val dir = "build/supersede-tests/failures"
  val () = _fresh(dir)
  val () = _write_text(dir, "gh-fail", "")
  val gh_fails = _judge(dir, _group(), 1, "", "", "", "Cancelled")
  val () = _fresh(dir)
  val () = _lists(dir, "not json", "[]")
  val not_json = _judge(dir, _group(), 1, "", "", "", "Cancelled")
  val () = _fresh(dir)
  val () = _lists(dir, "[]", "{}")
  val not_array = _judge(dir, _group(), 1, "", "", "", "Cancelled")
  val () = _fresh(dir)
  val () = _lists(dir, "[{\"databaseId\":1}]", "[]")
  val lacks_fields = _judge(dir, _group(), 1, "", "", "", "Cancelled")
  val () = _fresh(dir)
  val () = _lists(dir, "[3]", "[]")
  val not_object = _judge(dir, _group(), 1, "", "", "", "Cancelled")
  val () = _fresh(dir)
  val () = _lists(dir, "[{\"databaseId\":\"1\",\"headBranch\":\"b\",\"headSha\":\"c\",\"status\":\"queued\"}]", "[]")
  val id_text = _judge(dir, _group(), 1, "", "", "", "Cancelled")
  val () = _fresh(dir)
  val no_answer = _judge(dir, _group(), 1, "", "", "", "Cancelled")
in gh_fails && not_json && not_array && lacks_fields && not_object && id_text && no_answer end

(* The requested group's ref must be a queue ref: no gh call is made *)
fn test_group_ref_is_checked (): bool = let
  val dir = "build/supersede-tests/group-ref"
  val () = _fresh(dir)
  val () = _lists(dir, "[]", "[]")
  val plain = _judge(dir, $L.list_vt_cons(arg_text("bats-lang/quire"), $L.list_vt_cons(arg_text("check.yml"),
    $L.list_vt_cons(arg_text("refs/heads/main"), args1(arg_text("2222222222222222222222222222222222222222"))))), 1, "", "", "", "Cancelled")
  val large = _judge(dir, $L.list_vt_cons(arg_text("bats-lang/quire"), $L.list_vt_cons(arg_text("check.yml"),
    $L.list_vt_cons(arg_text("gh-readonly-queue/main/pr-1234567890-2222"), args1(arg_text("2222222222222222222222222222222222222222"))))), 1, "", "", "", "Cancelled")
  val quiet = _file_judge(dir, "gh-calls.txt", "", "run")
in plain && large && quiet end

(* Arguments it does not take: status 2 and the usage, no gh call *)
fn test_arguments_are_refused (): bool = let
  val dir = "build/supersede-tests/arguments"
  val () = _fresh(dir)
  val () = _lists(dir, "[]", "[]")
  val usage = "usage: supersede REPOSITORY WORKFLOW HEAD_REF HEAD_SHA"
  val none = _judge(dir, no_arguments(), 2, usage, "", "", "Cancelled")
  val no_slash = _judge(dir, $L.list_vt_cons(arg_text("quire"), $L.list_vt_cons(arg_text("check.yml"),
    $L.list_vt_cons(arg_text("gh-readonly-queue/main/pr-7-2222"), args1(arg_text("2222222222222222222222222222222222222222"))))), 2, usage, "", "", "Cancelled")
  val short_sha = _judge(dir, $L.list_vt_cons(arg_text("bats-lang/quire"), $L.list_vt_cons(arg_text("check.yml"),
    $L.list_vt_cons(arg_text("gh-readonly-queue/main/pr-7-2222"), args1(arg_text("2222"))))), 2, usage, "", "", "Cancelled")
  val upper_sha = _judge(dir, $L.list_vt_cons(arg_text("bats-lang/quire"), $L.list_vt_cons(arg_text("check.yml"),
    $L.list_vt_cons(arg_text("gh-readonly-queue/main/pr-7-2222"), args1(arg_text("ABCDEF0123456789ABCDEF0123456789ABCDEF01"))))), 2, usage, "", "", "Cancelled")
  val path_workflow = _judge(dir, $L.list_vt_cons(arg_text("bats-lang/quire"), $L.list_vt_cons(arg_text(".github/check.yml"),
    $L.list_vt_cons(arg_text("gh-readonly-queue/main/pr-7-2222"), args1(arg_text("2222222222222222222222222222222222222222"))))), 2, usage, "", "", "Cancelled")
  val extra = _judge(dir, $L.list_vt_cons(arg_text("bats-lang/quire"), $L.list_vt_cons(arg_text("check.yml"),
    $L.list_vt_cons(arg_text("gh-readonly-queue/main/pr-7-2222"), args2(arg_text("2222222222222222222222222222222222222222"), arg_text("more"))))), 2, usage, "", "", "Cancelled")
  val quiet = _file_judge(dir, "gh-calls.txt", "", "run")
in none && no_slash && short_sha && upper_sha && path_workflow && extra && quiet end

end
