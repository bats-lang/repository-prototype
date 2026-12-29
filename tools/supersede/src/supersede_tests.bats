(* supersede_tests -- the tests of supersede (bats-lang/repository-prototype#522), run by
   `bats test` in tools/supersede after `bats build`. Keyword: supersede tests.

   In this process: the parse of a head branch (parse_queue_ref), the read of what gh run list
   writes (listing_of_text: every way it is not a listing of runs, each refused with its first bytes kept) and the
   rule (decide) on listings planted as JSON.

   Run as a program: each case writes the listings gh is to print (gh-runs-queued.json,
   gh-runs-in_progress.json) under build/supersede-tests/<case>, copies the package's own
   gh_stand_in there as bin/gh, and runs the built dist/debug/supersede in that directory with
   bin first on PATH, for each outcome of quire's supersede.yml: no run for the requested group,
   no superseded run, runs cancelled, a cancel that fails because the run finished; and for each
   way it stops: gh could not list the runs (the queued ones, then those in progress), a listing
   too long or not JSON, a ref that is not a queue ref, arguments it does not take. Its standard
   output and exit status are judged; a failing case prints what it saw. *)

#include "share/atspre_staload.hats"

#use array as A
#use arith as AR
#use builder as B
#use file as F
#use list as L
#use process as P
#use result as R

staload "supersede.sats"

(* ============================================================
   In this process
   ============================================================ *)

(* The requested group of every case: its sha, and its queue ref, of pull request 7 *)
#define GROUP_SHA "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
#define PR7 "gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc"


fn _drop_ref (branch: queue_ref): void =
  case+ branch of
  | ~Queue_ref(_) => ()
  | ~Not_a_queue_ref() => ()

fun _drop_runs {k:nat} .<k>. (runs: run_list(k)): void =
  case+ runs of
  | ~Runs_end() => ()
  | ~Run_cons(_, branch, _, _, rest) => let
      val () = _drop_ref(branch)
    in _drop_runs(rest) end

fun _drop_ids {k:nat} .<k>. (ids: id_list(k)): void =
  case+ ids of
  | ~Ids_end() => ()
  | ~Id_cons(_, rest) => _drop_ids(rest)

(* The branch text parsed *)
fn _parsed {text_len:nat | text_len <= 4096} (text: string text_len): queue_ref = let
  var out : $B.builder(0) = $B.create()
  val () = $B.bput(out, text)
  val @(cells, length) = $B.to_arr(out)
  val branch = parse_queue_ref(cells, 0, length)
  val () = $A.free<byte>(cells)
in branch end

(* Whether the branch text is a queue ref of the pull request *)
fn _is_queue_ref_of {text_len:nat | text_len <= 4096} (text: string text_len, pull_request: int): bool =
  case+ _parsed(text) of
  | ~Queue_ref(number) => number = pull_request
  | ~Not_a_queue_ref() => false

(* Whether the branch text is not a queue ref *)
fn _is_not_queue_ref {text_len:nat | text_len <= 4096} (text: string text_len): bool =
  case+ _parsed(text) of
  | ~Queue_ref(_) => false
  | ~Not_a_queue_ref() => true

(* The listing read from the JSON text, with the group's sha *)
fn _listing {json_len:nat | json_len <= 4096} (json: string json_len): listing = let
  var text : $B.builder(0) = $B.create()
  val () = $B.bput(text, json)
  val @(text_cells, text_len) = $B.to_arr(text)
  var sha : $B.builder(0) = $B.create()
  val () = $B.bput(sha, GROUP_SHA)
  val @(sha_cells, sha_len) = $B.to_arr(sha)
  val read = listing_of_text(text_cells, text_len, sha_cells, 0, sha_len)
  val () = $A.free<byte>(text_cells)
  val () = $A.free<byte>(sha_cells)
in read end

(* Whether the bytes first[0, shown) are the first bytes of the text, at most 200 *)
fun _shows_from {l:agz}{shown:nat | shown <= 200}{text_len:nat}{i:nat | i <= shown} .<shown - i>.
  (first: !$A.arr(byte, l, 200), shown: int shown, text: string text_len, text_length: int text_len, i: int i): bool =
  if i >= shown then true
  else if text_length <= i then false
  else if byte2int0($A.get<byte>(first, i)) = char2int0(string_get_at(text, i)) then _shows_from(first, shown, text, text_length, i + 1)
  else false

(* Whether the JSON text is refused as a listing gh's --json rules out, its first bytes kept *)
fn _refused {json_len:nat | json_len <= 4096} (json: string json_len): bool =
  case+ _listing(json) of
  | ~Listing_read(runs) => let
      val () = _drop_runs(runs)
      val () = println! ("FAIL: read as runs: ", json)
    in false end
  | ~Listing_unreadable(reason) =>
    (case+ reason of
     | ~Listing_unexpected(first, shown) => let
         val json_length = g1u2i(string1_length(json))
         val want = (if json_length <= 200 then json_length else 200): int
         val right = shown = want && _shows_from(first, shown, json, json_length, 0)
         val () = $A.free<byte>(first)
         val () = if right then () else println! ("FAIL: ", json, " refused with other bytes")
       in right end
     | ~Gh_could_not_list() => let val () = println! ("FAIL: ", json, " refused as gh's failure") in false end
     | ~Listing_too_long() => let val () = println! ("FAIL: ", json, " refused as too long") in false end)

fn _drop_reason (reason: unreadable): void =
  case+ reason of
  | ~Gh_could_not_list() => ()
  | ~Listing_too_long() => ()
  | ~Listing_unexpected(first, _) => $A.free<byte>(first)

(* The decision on the runs of the JSON text, for pull request 7 *)
fn _decision {json_len:nat | json_len <= 4096} (json: string json_len): decision =
  case+ _listing(json) of
  | ~Listing_read(runs) => decide(runs, 7)
  | ~Listing_unreadable(reason) => let
      val () = _drop_reason(reason)
      val () = println! ("FAIL: not read: ", json)
    in No_group_run() end

(* Whether the ids are the two expected ones *)
fn _ids_are {k:nat} (ids: id_list(k), first: lint, second: lint): bool =
  case+ ids of
  | ~Ids_end() => false
  | ~Id_cons(one, rest) =>
    (case+ rest of
     | ~Ids_end() => false
     | ~Id_cons(two, more) => let
         val none_more = (case+ more of | ~Ids_end() => true | ~Id_cons(_, others) => let val () = _drop_ids(others) in false end): bool
       in one = first && two = second && none_more end)

(* Whether the decision supersedes the ids for the group's run *)
fn _superseded_are (made: decision, group_run: lint, first: lint, second: lint): bool =
  case+ made of
  | ~No_group_run() => false
  | ~Nothing_superseded(_) => false
  | ~Superseded(run, ids) => let
      val right = _ids_are(ids, first, second)
    in run = group_run && right end

(* ============================================================
   Run as a program
   ============================================================ *)

fun _copy_from {l,to_l:agz}{c,to_c:pos}{len:nat | len <= c; len <= to_c}{i:nat | i <= len} .<len - i>.
  (from: !$A.arr(byte, l, c), to: !$A.arr(byte, to_l, to_c), len: int len, i: int i): void =
  if i >= len then ()
  else let
    val () = $A.set<byte>(to, i, $A.get<byte>(from, i))
  in _copy_from(from, to, len, i + 1) end

(* The content written to the open file: whether all of it was *)
fn _write_text {content_len:nat | content_len <= 4096} (fd: !$F.fd, content: string content_len): bool = let
  val content_length = g1u2i(string1_length(content))
in
  if content_length <= 0 then true
  else let
    var text : $B.builder(0) = $B.create()
    val () = $B.bput(text, content)
    val @(text_cells, text_len) = $B.to_arr(text)
    val exact = $A.alloc<byte>(content_length)
    val () = _copy_from(text_cells, exact, content_length, 0)
    val () = $A.free<byte>(text_cells)
    val @(frozen, view) = $A.freeze<byte>(exact)
    val answer = $F.file_write(fd, view, content_length)
    val () = $A.drop<byte>(frozen, view)
    val () = $A.free<byte>($A.thaw<byte>(frozen))
  in
    case+ answer of
    | ~$R.ok(_) => true
    | ~$R.err(_) => false
  end
end

(* The file dir/name made to hold the content: whether it was written whole *)
fn _write {dir_len,name_len,content_len:nat | dir_len < 200; name_len < 200; content_len <= 4096}
  (dir: string dir_len, name: string name_len, content: string content_len): bool = let
  var path : $B.builder(0) = $B.create()
  val () = $B.bput(path, dir)
  val () = $B.bput(path, "/")
  val () = $B.bput(path, name)
  val () = $B.put_char(path, 0)
  val @(path_cells, path_len) = $B.to_arr(path)
  val exact = $A.alloc<byte>(path_len)
  val () = _copy_from(path_cells, exact, path_len, 0)
  val () = $A.free<byte>(path_cells)
  val @(path_frozen, path_view) = $A.freeze<byte>(exact)
  val opened = $F.file_open(path_view, path_len, $F.WriteOnly(), $F.CreateOrTruncate(), 420)
  val () = $A.drop<byte>(path_frozen, path_view)
  val () = $A.free<byte>($A.thaw<byte>(path_frozen))
in
  case+ opened of
  | ~$R.err(_) => false
  | ~$R.ok(fd) => let
      val written = _write_text(fd, content)
      val () = $R.discard<int><$F.io_error>($F.file_close(fd))
    in written end
end

(* An argument of the texts first and second joined *)
fn _joined {first_len,second_len:nat | first_len < 2048; second_len < 2048} (first: string first_len, second: string second_len): $P.arg_entry = let
  var out : $B.builder(0) = $B.create()
  val () = $B.bput(out, first)
  val () = $B.bput(out, second)
  val @(cells, length) = $B.to_arr(out)
in @(cells, length) end

(* A fresh dir with the stand-in gh as bin/gh, and no listing *)
fn _fresh_dir {dir_len:nat | dir_len < 200} (dir: string dir_len): bool = let
  val removed = run_ok("rm", $L.list_vt_cons(arg_text("-rf"), $L.list_vt_cons(arg_text("--"), $L.list_vt_cons(arg_text(dir), $L.list_vt_nil()))), false)
  val made = run_ok("mkdir", $L.list_vt_cons(arg_text("-p"), $L.list_vt_cons(arg_text("--"), $L.list_vt_cons(_joined(dir, "/bin"), $L.list_vt_nil()))), false)
  val copied = run_ok("cp", $L.list_vt_cons(arg_text("dist/debug/gh_stand_in"), $L.list_vt_cons(_joined(dir, "/bin/gh"), $L.list_vt_nil())), false)
in removed && made && copied end

(* A fresh dir with the stand-in gh as bin/gh, and the listings of the queued runs and of the
   runs in progress (none is written for a text "-") *)
fn _fresh {dir_len,queued_len,in_progress_len:nat | dir_len < 200; queued_len <= 4096; in_progress_len <= 4096}
  (dir: string dir_len, queued: string queued_len, in_progress: string in_progress_len): bool = let
  val ready = _fresh_dir(dir)
  val queued_written = (if queued = "-" then true else _write(dir, "gh-runs-queued.json", queued)): bool
  val in_progress_written = (if in_progress = "-" then true else _write(dir, "gh-runs-in_progress.json", in_progress)): bool
in ready && queued_written && in_progress_written end

(* The directory text with a zero after it, as the bytes of an array with the proof of that zero *)
fn _directory_cells {n:nat | n < 524288} (directory: $B.builder(n))
  : [l:agz][cs:$A.cells][k:nat | k < 524288] ($P.NUL_AT(cs, 524288, k) | $A.barr(l, 524288, cs)) = let
  var text = directory
  val () = $B.put_char(text, 0)
  val @(byte_array, length) = $B.to_arr(text)
  val (cells | cell_array) = $A.barr_of_arr(byte_array)
  val (set | cell_array) = $A.barr_set(cell_array, length - 1, 0)
  prval length_ok = $A.setc_len(set, cells)
  prval nul_ok = $A.setc_nth_same(set)
  prval nul = $P.NUL_mk(length_ok, nul_ok)
in (nul | cell_array) end

fun _put_from {l:agz}{c:pos}{stop:nat | stop <= c}{i:nat | i <= stop}{m:nat | m + (stop - i) <= 524288} .<stop - i>.
  (text: !$A.arr(byte, l, c), i: int i, stop: int stop, out: !$B.builder(m) >> $B.builder(m + (stop - i))): void =
  if i >= stop then ()
  else let
    val () = $B.put_char(out, $AR.low_byte(byte2int0($A.get<byte>(text, i))))
  in _put_from(text, i + 1, stop, out) end

fun _chunks_into {count:nat}{m:nat | m <= 524288} .<count>.
  (chunks: $B.rope_sized_list(count), out: !$B.builder(m) >> $B.builder_v): void =
  case+ chunks of
  | ~$B.rope_sized_nil() => ()
  | ~$B.rope_sized_cons(chunk, used, rest) =>
    if $B.length(out) + used > 524288 then let
      val () = $A.free<byte>(chunk)
      val () = $B.rope_sized_list_free(rest)
    in () end
    else let
      val () = _put_from(chunk, 0, used, out)
      val () = $A.free<byte>(chunk)
    in _chunks_into(rest, out) end

(* How a program run by a test ended: its exit status, or it did not run to an exit *)
datavtype ended =
  | Exited of (int)
  | Not_exited

(* The program (a path from dir) run in dir with the arguments, bin first on PATH: how it ended,
   its standard output in out *)
fn _run_in {dir_len,program_len:nat | dir_len < 200; program_len < 4096}
  (dir: string dir_len, program: string program_len, arguments: $L.listv($P.arg_entry), out: !$B.builder(0) >> $B.builder_v): ended = let
  var directory : $B.builder(0) = $B.create()
  val () = $B.bput(directory, dir)
  val (nul | cells) = _directory_cells(directory)
  val @(frozen, view) = $A.barr_freeze(cells)
  val answer = $P.run_status_in_directory_proved(nul | "env", view, 524288,
    $L.list_vt_cons(arg_text("PATH=bin:/usr/bin:/bin"), $L.list_vt_cons(arg_text(program), arguments)))
  val () = $A.cborrow_drop(frozen, view)
  val () = $A.barr_free($A.barr_thaw(frozen))
in
  case+ answer of
  | ~$R.ok(exited) =>
    (case+ exited of
     | ~$P.run_exit_mk(status, output, error_text) => let
         val () = $B.rope_sized_list_free($B.sized_rope_chunks(error_text))
         val () = _chunks_into($B.sized_rope_chunks(output), out)
       in Exited(status) end)
  | ~$R.err(failure) => let
      val () = $B.rope_sized_list_free($B.sized_rope_chunks($P.run_directory_failure_message(failure)))
    in Not_exited() end
end

(* Whether the program ended with the exit status want; a run that did not end so says how it ended *)
fn _exited_with {dir_len:nat}(dir: string dir_len, made: ended, want: int): bool =
  case+ made of
  | ~Exited(status) =>
    if status = want then true
    else let
      val () = println! ("FAIL ", dir, ": exited ", status, " (", want, " wanted)")
    in false end
  | ~Not_exited() => let
      val () = println! ("FAIL ", dir, ": did not run to an exit (", want, " wanted)")
    in false end

(* The four arguments of a case: the repository and workflow the stand-in answers, the ref, the sha *)
fn _arguments {ref_len,sha_len:nat | ref_len <= 4096; sha_len <= 4096} (ref: string ref_len, sha: string sha_len): $L.listv($P.arg_entry) =
  $L.list_vt_cons(arg_text("example/repository"), $L.list_vt_cons(arg_text("check.yml"),
  $L.list_vt_cons(arg_text(ref), $L.list_vt_cons(arg_text(sha), $L.list_vt_nil()))))

fun _has_from {l:agz}{len:nat | len <= 524288}{i:nat | i <= len}{needle_len:pos} .<len - i>.
  (text: !$A.arr(byte, l, 524288), len: int len, i: int i, needle: string needle_len): bool =
  if i >= len then false
  else
    (case+ literal_at(text, len, i, needle) of
     | ~Place_at(_) => true
     | ~No_place() => _has_from(text, len, i + 1, needle))

(* Whether the output text[0, len) is exactly whole when exact, else holds whole and also *)
fn _output_is {l:agz}{len:nat | len <= 524288}{whole_len,also_len:pos}
  (exact: bool, text: !$A.arr(byte, l, 524288), len: int len, whole: string whole_len, also: string also_len): bool =
  if exact then text_is(text, len, whole) else _has_from(text, len, 0, whole) && _has_from(text, len, 0, also)

(* A case that failed says what it saw *)
fn _report {l:agz}{len:nat | len <= 524288}{dir_len:nat}
  (good: bool, text: !$A.arr(byte, l, 524288), len: int len, dir: string dir_len): void =
  if good then ()
  else let
    val () = println! ("FAIL ", dir, ": supersede's output:")
  in print_text(text, 0, len) end

(* Runs supersede in dir with the arguments and judges it: the exit status is want; the output is
   exactly the text whole when exact, else it holds the text whole and the text also *)
fn _judge {dir_len:nat | dir_len < 200}{whole_len,also_len:pos}
  (dir: string dir_len, arguments: $L.listv($P.arg_entry), want: int, exact: bool, whole: string whole_len, also: string also_len): bool = let
  var out : $B.builder(0) = $B.create()
  val made = _run_in(dir, "../../../dist/debug/supersede", arguments, out)
  val @(text, len) = $B.to_arr(out)
  val status_right = _exited_with(dir, made, want)
  val output_right = _output_is(exact, text, len, whole, also)
  val good = status_right && output_right
  val () = _report(good, text, len, dir)
  val () = $A.free<byte>(text)
in good end


(* ============================================================
   The cases
   ============================================================ *)

$UNITTEST.run begin

(* A queue ref names its pull request; a base may hold a slash *)
fn test_a_queue_ref_names_its_pull_request (): bool =
  _is_queue_ref_of("gh-readonly-queue/main/pr-886-0123456789abcdef0123456789abcdef01234567", 886)
  && _is_queue_ref_of("gh-readonly-queue/release/2.0/pr-12-0123456789abcdef0123456789abcdef01234567", 12)
  && _is_queue_ref_of("gh-readonly-queue/main/pr-123456789-0123456789abcdef0123456789abcdef01234567", 123456789)

(* The ref the merge_group event gives as head_ref, refs/heads/ before the branch (quire run
   48462973188), names its pull request as the branch does (#1004) *)
fn test_the_full_ref_of_the_event_names_its_pull_request (): bool =
  _is_queue_ref_of("refs/heads/gh-readonly-queue/main/pr-1396-30ea357a3436bd395d0dff863e8c53829cecf8dd", 1396)
  && _is_queue_ref_of("refs/heads/gh-readonly-queue/release/2.0/pr-12-0123456789abcdef0123456789abcdef01234567", 12)

(* Every other branch is not a queue ref: another branch, no base, no number, a number of ten
   digits, no dash after it, a sha of 39 digits, of 41, with a capital, another word than pr,
   another full ref, a queue ref under refs/tags/ or after a doubled refs/heads/ *)
fn test_other_branches_are_not_queue_refs (): bool =
  _is_not_queue_ref("main")
  && _is_not_queue_ref("refs/heads/main")
  && _is_not_queue_ref("refs/tags/gh-readonly-queue/main/pr-7-0123456789abcdef0123456789abcdef01234567")
  && _is_not_queue_ref("refs/heads/refs/heads/gh-readonly-queue/main/pr-7-0123456789abcdef0123456789abcdef01234567")
  && _is_not_queue_ref("refs/heads/gh-readonly-queue/pr-7-0123456789abcdef0123456789abcdef01234567")
  && _is_not_queue_ref("gh-readonly-queue/pr-7-0123456789abcdef0123456789abcdef01234567")
  && _is_not_queue_ref("gh-readonly-queue/main/pr--0123456789abcdef0123456789abcdef01234567")
  && _is_not_queue_ref("gh-readonly-queue/main/pr-1234567890-0123456789abcdef0123456789abcdef01234567")
  && _is_not_queue_ref("gh-readonly-queue/main/pr-7")
  && _is_not_queue_ref("gh-readonly-queue/main/pr-7x0123456789abcdef0123456789abcdef01234567")
  && _is_not_queue_ref("gh-readonly-queue/main/pr-7-0123456789abcdef0123456789abcdef0123456")
  && _is_not_queue_ref("gh-readonly-queue/main/pr-7-0123456789abcdef0123456789abcdef012345678")
  && _is_not_queue_ref("gh-readonly-queue/main/pr-7-0123456789ABCDEF0123456789abcdef01234567")
  && _is_not_queue_ref("gh-readonly-queue/main/br-7-0123456789abcdef0123456789abcdef01234567")

(* What is not JSON, or not a list, is refused, its first bytes kept *)
fn test_a_listing_that_is_not_a_list_is_refused (): bool =
  _refused("")
  && _refused("[{]")
  && _refused("null")
  && _refused("true")
  && _refused("1")
  && _refused("\"runs\"")
  && _refused("{}")

(* A run that is not an object is refused, after runs that are read too *)
fn test_a_run_that_is_not_an_object_is_refused (): bool =
  _refused("[null]")
  && _refused("[false]")
  && _refused("[1]")
  && _refused("[\"run\"]")
  && _refused("[[]]")
  && _refused("[{\"databaseId\":1,\"headBranch\":\"main\",\"headSha\":\"aaaa\",\"status\":\"queued\"},null]")

(* A run whose field is missing, or is not a string or a number, is refused; the runs after it,
   of a queue ref and not, are dropped *)
fn test_a_run_without_its_fields_is_refused (): bool =
  _refused("[{\"databaseId\":1,\"headBranch\":null,\"headSha\":\"aaaa\",\"status\":\"queued\"}]")
  && _refused("[{\"databaseId\":1,\"headBranch\":true,\"headSha\":\"aaaa\",\"status\":\"queued\"}]")
  && _refused("[{\"databaseId\":1,\"headBranch\":[],\"headSha\":\"aaaa\",\"status\":\"queued\"}]")
  && _refused("[{\"databaseId\":1,\"headBranch\":{},\"headSha\":\"aaaa\",\"status\":\"queued\"}]")
  && _refused("[{\"databaseId\":1,\"headBranch\":\"main\",\"headSha\":\"aaaa\"}]")
  && _refused("[{\"databaseId\":1,\"headSha\":\"aaaa\",\"status\":\"queued\"},{\"databaseId\":2,\"headBranch\":\"gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"aaaa\",\"status\":\"queued\"},{\"databaseId\":3,\"headBranch\":\"main\",\"headSha\":\"aaaa\",\"status\":\"queued\"}]")

(* A databaseId that is not 1 to 18 digits is refused *)
fn test_a_run_id_that_is_not_digits_is_refused (): bool =
  _refused("[{\"databaseId\":\"12a\",\"headBranch\":\"main\",\"headSha\":\"aaaa\",\"status\":\"queued\"}]")
  && _refused("[{\"databaseId\":\"\",\"headBranch\":\"main\",\"headSha\":\"aaaa\",\"status\":\"queued\"}]")
  && _refused("[{\"databaseId\":1234567890123456789,\"headBranch\":\"main\",\"headSha\":\"aaaa\",\"status\":\"queued\"}]")

(* The rule: the group's run is its highest id (500, not 200); 400 and 300 are cancelled, in the
   order listed; never a finished run (450), another pull request's (350), a branch that is not a
   queue ref (320), a newer run (40365402990), a run of the group's sha (200) *)
fn test_the_rule_picks_the_superseded_runs (): bool =
  _superseded_are(_decision("[{\"databaseId\":500,\"headBranch\":\"gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\",\"status\":\"queued\"},{\"databaseId\":400,\"headBranch\":\"gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"status\":\"in_progress\"},{\"databaseId\":450,\"headBranch\":\"gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"status\":\"completed\"},{\"databaseId\":350,\"headBranch\":\"gh-readonly-queue/main/pr-8-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"status\":\"queued\"},{\"databaseId\":320,\"headBranch\":\"main\",\"headSha\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"status\":\"queued\"},{\"databaseId\":300,\"headBranch\":\"gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"status\":\"queued\"},{\"databaseId\":40365402990,\"headBranch\":\"gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"status\":\"queued\"},{\"databaseId\":200,\"headBranch\":\"gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\",\"status\":\"queued\"}]"), 500L, 400L, 300L)

(* No listed run has the group's head: nothing, whatever the other runs are *)
fn test_no_run_of_the_group_decides_nothing (): bool = let
  val made = _decision("[{\"databaseId\":400,\"headBranch\":\"gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"status\":\"queued\"},{\"databaseId\":300,\"headBranch\":\"main\",\"headSha\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"status\":\"queued\"}]")
  val empty = _decision("[]")
  val right = (case+ made of | ~No_group_run() => true | ~Nothing_superseded(_) => false | ~Superseded(_, ids) => let val () = _drop_ids(ids) in false end): bool
  val right_empty = (case+ empty of | ~No_group_run() => true | ~Nothing_superseded(_) => false | ~Superseded(_, ids) => let val () = _drop_ids(ids) in false end): bool
in right && right_empty end

(* The group has a run and no older run of its pull request is live *)
fn test_no_superseded_run_is_said (): bool =
  case+ _decision("[{\"databaseId\":500,\"headBranch\":\"gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\",\"status\":\"queued\"},{\"databaseId\":600,\"headBranch\":\"gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"status\":\"queued\"}]") of
  | ~No_group_run() => false
  | ~Nothing_superseded(group_run) => group_run = 500L
  | ~Superseded(_, ids) => let val () = _drop_ids(ids) in false end

(* quire's shell, outcome some cancelled: the runs of both listings that the group supersedes are
   cancelled, the queued first, each said *)
fn test_cancels_the_superseded_runs (): bool = let
  val dir = "build/supersede-tests/cancelled"
  val ready = _fresh(dir,
    "[{\"databaseId\":500,\"headBranch\":\"gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\",\"status\":\"queued\"},{\"databaseId\":300,\"headBranch\":\"gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"status\":\"queued\"}]",
    "[{\"databaseId\":40365402990,\"headBranch\":\"gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"status\":\"in_progress\"},{\"databaseId\":400,\"headBranch\":\"gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"status\":\"in_progress\"}]")
in
  ready && _judge(dir, _arguments(PR7, GROUP_SHA), 0, true,
    "Cancelled superseded run 300 of pull request #7 (requested group run 500)\nCancelled superseded run 400 of pull request #7 (requested group run 500)\n", "-")
end

(* The group's run, whose status is changing, is in neither listing by status (#1251: 7 of 89 runs
   in quire's queue said the group had no run while it was going); it is seen, and the older run is
   cancelled *)
fn test_a_run_whose_status_changes_between_listings_is_seen (): bool = let
  val dir = "build/supersede-tests/status-changes"
  val ready = _fresh_dir(dir)
  val queued = _write(dir, "gh-runs-queued.json", "[]")
  val in_progress = _write(dir, "gh-runs-in_progress.json",
    "[{\"databaseId\":300,\"headBranch\":\"gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"status\":\"in_progress\"}]")
  val every = _write(dir, "gh-runs.json",
    "[{\"databaseId\":500,\"headBranch\":\"gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\",\"status\":\"in_progress\"},{\"databaseId\":300,\"headBranch\":\"gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"status\":\"in_progress\"}]")
in
  ready && queued && in_progress && every && _judge(dir, _arguments(PR7, GROUP_SHA), 0, true,
    "Cancelled superseded run 300 of pull request #7 (requested group run 500)\n", "-")
end

(* quire's shell, outcome a cancel that fails: the run finished; it is said, the other is still
   cancelled, and the exit is 0 *)
fn test_a_run_that_finished_is_said (): bool = let
  val dir = "build/supersede-tests/finished"
  val ready = _fresh(dir,
    "[{\"databaseId\":500,\"headBranch\":\"gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\",\"status\":\"queued\"},{\"databaseId\":300,\"headBranch\":\"gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"status\":\"queued\"}]",
    "[{\"databaseId\":400,\"headBranch\":\"gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"status\":\"in_progress\"}]")
  val finished = _write(dir, "gh-finished-300", "")
in
  ready && finished && _judge(dir, _arguments(PR7, GROUP_SHA), 0, false,
    "gh stand-in: run 300 has already finished\nnext step: read its standard error above and fix what it names\nCould not cancel run 300 (already finished?)\nCancelled superseded run 400 of pull request #7 (requested group run 500)\n",
    "gh run cancel 300 --repo example/repository failed: exited with status 1\n")
end

(* quire's shell, outcome no run for the group: nothing is cancelled *)
fn test_no_run_for_the_group_cancels_nothing (): bool = let
  val dir = "build/supersede-tests/no-group-run"
  val ready = _fresh(dir,
    "[{\"databaseId\":300,\"headBranch\":\"gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"status\":\"queued\"}]", "[]")
in
  ready && _judge(dir, _arguments(PR7, GROUP_SHA), 0, true,
    "No check.yml run for the requested group aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa: nothing is cancelled\n", "-")
end

(* quire's shell, outcome no superseded run *)
fn test_no_superseded_run_cancels_nothing (): bool = let
  val dir = "build/supersede-tests/none-superseded"
  val ready = _fresh(dir, "[]",
    "[{\"databaseId\":500,\"headBranch\":\"gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\",\"status\":\"in_progress\"}]")
in
  ready && _judge(dir, _arguments(PR7, GROUP_SHA), 0, true,
    "No superseded run of pull request #7 (requested group run 500)\n", "-")
end

(* gh could not list the queued runs: nothing is cancelled, exit 1 *)
fn test_a_failed_listing_of_queued_runs_stops (): bool = let
  val dir = "build/supersede-tests/queued-not-listed"
  val ready = _fresh(dir, "-", "[]")
in
  ready && _judge(dir, _arguments(PR7, GROUP_SHA), 1, false,
    "supersede: the queued runs: gh could not list the runs, as its message above says: nothing is cancelled\n",
    "its standard error:\ngh stand-in: there is no gh-runs-queued.json\n")
end

(* gh could not list the runs in progress: nothing is cancelled, exit 1 *)
fn test_a_failed_listing_of_runs_in_progress_stops (): bool = let
  val dir = "build/supersede-tests/in-progress-not-listed"
  val ready = _fresh(dir,
    "[{\"databaseId\":300,\"headBranch\":\"gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"status\":\"queued\"},{\"databaseId\":200,\"headBranch\":\"main\",\"headSha\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"status\":\"queued\"}]", "-")
in
  ready && _judge(dir, _arguments(PR7, GROUP_SHA), 1, false,
    "supersede: the runs in progress: gh could not list the runs, as its message above says: nothing is cancelled\n",
    "its standard error:\ngh stand-in: there is no gh-runs-in_progress.json\n")
end

(* A listing that is not JSON stops it, with the words of the read *)
fn test_a_listing_that_is_not_json_stops (): bool = let
  val dir = "build/supersede-tests/not-json"
  val ready = _fresh(dir, "[{]", "[]")
in
  ready && _judge(dir, _arguments(PR7, GROUP_SHA), 1, true,
    "supersede: the queued runs: gh run list wrote what its --json listing of runs rules out: nothing is cancelled\nits first bytes (at most 200): [{]\nnext step: compare that with gh's --json databaseId,headBranch,headSha,status (a list of objects with those four fields, the id a number) and change supersede for the gh that wrote it\n", "-")
end

(* A listing of more than 524288 bytes stops it *)
fn test_a_listing_too_long_stops (): bool = let
  val dir = "build/supersede-tests/too-long"
  val ready = _fresh(dir, "-", "[]")
  val written = run_ok("dd", $L.list_vt_cons(arg_text("if=/dev/zero"), $L.list_vt_cons(_joined("of=", "build/supersede-tests/too-long/gh-runs-queued.json"),
    $L.list_vt_cons(arg_text("bs=1000"), $L.list_vt_cons(arg_text("count=600"), $L.list_vt_nil())))), false)
in
  ready && written && _judge(dir, _arguments(PR7, GROUP_SHA), 1, true,
    "supersede: the queued runs: gh run list wrote more than 524288 bytes: nothing is cancelled\nnext step: run gh run list with the same arguments and see what it writes: 100 runs of four fields take far less\n", "-")
end

(* A ref that is not a queue ref stops it before gh is called *)
fn test_a_ref_that_is_not_a_queue_ref_stops (): bool = let
  val dir = "build/supersede-tests/not-a-queue-ref"
  val ready = _fresh(dir, "-", "-")
in
  ready && _judge(dir, _arguments("main", GROUP_SHA), 1, true,
    "supersede: main is not a merge-queue ref (refs/heads/gh-readonly-queue/<base>/pr-<number>-<40 hex>, or the branch alone): nothing is cancelled\nnext step: pass the merge_group event's head_ref (github.event.merge_group.head_ref) as QUEUE_REF\n", "-")
end

(* Three arguments, or five, are not taken *)
fn test_other_arguments_are_not_taken (): bool = let
  val dir = "build/supersede-tests/usage"
  val ready = _fresh(dir, "-", "-")
  val three = _judge(dir, $L.list_vt_cons(arg_text("example/repository"), $L.list_vt_cons(arg_text("check.yml"), $L.list_vt_cons(arg_text(PR7), $L.list_vt_nil()))),
    2, true, "usage: supersede REPOSITORY WORKFLOW QUEUE_REF GROUP_SHA\n", "-")
  val five = _judge(dir, $L.list_vt_cons(arg_text("extra"), _arguments(PR7, GROUP_SHA)),
    2, true, "usage: supersede REPOSITORY WORKFLOW QUEUE_REF GROUP_SHA\n", "-")
in ready && three && five end

(* The stand-in gh refuses a call supersede does not make (exit 3): another command, and a cancel
   of another repository *)
fn test_the_stand_in_refuses_other_calls (): bool = let
  val dir = "build/supersede-tests/stand-in"
  val ready = _fresh(dir, "-", "-")
  var view_out : $B.builder(0) = $B.create()
  val view = _run_in(dir, "bin/gh", $L.list_vt_cons(arg_text("run"), $L.list_vt_cons(arg_text("view"), $L.list_vt_cons(arg_text("300"), $L.list_vt_nil()))), view_out)
  val @(view_text, _) = $B.to_arr(view_out)
  val () = $A.free<byte>(view_text)
  var cancel_out : $B.builder(0) = $B.create()
  val cancel = _run_in(dir, "bin/gh", $L.list_vt_cons(arg_text("run"), $L.list_vt_cons(arg_text("cancel"), $L.list_vt_cons(arg_text("300"),
    $L.list_vt_cons(arg_text("--repo"), $L.list_vt_cons(arg_text("other/repository"), $L.list_vt_nil()))))), cancel_out)
  val @(cancel_text, _) = $B.to_arr(cancel_out)
  val () = $A.free<byte>(cancel_text)
  val view_right = _exited_with(dir, view, 3)
  val cancel_right = _exited_with(dir, cancel, 3)
in ready && view_right && cancel_right end

end
