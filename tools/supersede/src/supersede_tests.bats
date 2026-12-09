(* supersede_tests -- the tests of supersede (bats-lang/repository-prototype#522), run by
   `bats test` in tools/supersede after `bats build`. Keyword: supersede tests.

   In this process: the parse of a head branch (parse_queue_ref), the read of what gh run list
   writes (listing_of_text: every way it is not a listing of runs, each with its words) and the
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

(* The pull request of the branch text parsed, ~1 when it is not a queue ref *)
fn _pull_request_of {text_len:nat | text_len <= 4096} (text: string text_len): int = let
  var out : $B.builder(0) = $B.create()
  val () = $B.bput(out, text)
  val @(cells, length) = $B.to_arr(out)
  val number =
    (case+ parse_queue_ref(cells, 0, length) of
     | ~Queue_ref(pull_request) => pull_request
     | ~Not_a_queue_ref() => ~1): int
  val () = $A.free<byte>(cells)
in number end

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

(* Whether the JSON text is refused with the words why *)
fn _refused {json_len,why_len:nat | json_len <= 4096} (json: string json_len, why: string why_len): bool =
  case+ _listing(json) of
  | ~Listing_read(runs) => let
      val () = _drop_runs(runs)
      val () = println! ("FAIL: read as runs: ", json)
    in false end
  | ~Listing_unreadable(said) =>
    if said = why then true
    else let
      val () = println! ("FAIL: ", json, " refused with: ", said)
    in false end

(* The decision on the runs of the JSON text, for pull request 7 *)
fn _decision {json_len:nat | json_len <= 4096} (json: string json_len): decision =
  case+ _listing(json) of
  | ~Listing_read(runs) => decide(runs, 7)
  | ~Listing_unreadable(said) => let
      val () = println! ("FAIL: not read: ", said)
    in No_group_run() end

(* Whether the ids are the expected ones, the last ~1 when there is one *)
fn _ids_are {k:nat} (ids: id_list(k), first: lint, second: lint): bool =
  case+ ids of
  | ~Ids_end() => false
  | ~Id_cons(one, rest) =>
    (case+ rest of
     | ~Ids_end() => one = first && second = ~1L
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

(* A fresh dir with the stand-in gh as bin/gh, and the listings of the queued runs and of the
   runs in progress (none is written for a text "-") *)
fn _fresh {dir_len,queued_len,in_progress_len:nat | dir_len < 200; queued_len <= 4096; in_progress_len <= 4096}
  (dir: string dir_len, queued: string queued_len, in_progress: string in_progress_len): bool = let
  val removed = run_ok("rm", $L.list_vt_cons(arg_text("-rf"), $L.list_vt_cons(arg_text("--"), $L.list_vt_cons(arg_text(dir), $L.list_vt_nil()))), false)
  val made = run_ok("mkdir", $L.list_vt_cons(arg_text("-p"), $L.list_vt_cons(arg_text("--"), $L.list_vt_cons(_joined(dir, "/bin"), $L.list_vt_nil()))), false)
  val copied = run_ok("cp", $L.list_vt_cons(arg_text("dist/debug/gh_stand_in"), $L.list_vt_cons(_joined(dir, "/bin/gh"), $L.list_vt_nil())), false)
  val queued_written = (if queued = "-" then true else _write(dir, "gh-runs-queued.json", queued)): bool
  val in_progress_written = (if in_progress = "-" then true else _write(dir, "gh-runs-in_progress.json", in_progress)): bool
in removed && made && copied && queued_written && in_progress_written end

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

(* supersede run in dir with the arguments, bin first on PATH: its exit status (~1 when it did not
   exit), its standard output in out *)
fn _supersede {dir_len:nat | dir_len < 200} (dir: string dir_len, arguments: $L.listv($P.arg_entry), out: !$B.builder(0) >> $B.builder_v): int = let
  var directory : $B.builder(0) = $B.create()
  val () = $B.bput(directory, dir)
  val (nul | cells) = _directory_cells(directory)
  val @(frozen, view) = $A.barr_freeze(cells)
  val answer = $P.run_status_in_directory_proved(nul | "env", view, 524288,
    $L.list_vt_cons(arg_text("PATH=bin:/usr/bin:/bin"), $L.list_vt_cons(arg_text("../../../dist/debug/supersede"), arguments)))
  val () = $A.cborrow_drop(frozen, view)
  val () = $A.barr_free($A.barr_thaw(frozen))
in
  case+ answer of
  | ~$R.ok(exited) =>
    (case+ exited of
     | ~$P.run_exit_mk(status, output, error_text) => let
         val () = $B.rope_sized_list_free($B.sized_rope_chunks(error_text))
         val () = _chunks_into($B.sized_rope_chunks(output), out)
       in status end)
  | ~$R.err(failure) => let
      val () = $B.rope_sized_list_free($B.sized_rope_chunks($P.run_directory_failure_message(failure)))
    in ~1 end
end

(* The four arguments of a case: the repository and workflow the stand-in answers, the ref, the sha *)
fn _arguments {ref_len,sha_len:nat | ref_len <= 4096; sha_len <= 4096} (ref: string ref_len, sha: string sha_len): $L.listv($P.arg_entry) =
  $L.list_vt_cons(arg_text("example/repository"), $L.list_vt_cons(arg_text("check.yml"),
  $L.list_vt_cons(arg_text(ref), $L.list_vt_cons(arg_text(sha), $L.list_vt_nil()))))

fun _has_from {l:agz}{len:nat | len <= 524288}{i:nat | i <= len}{needle_len:pos} .<len - i>.
  (text: !$A.arr(byte, l, 524288), len: int len, i: int i, needle: string needle_len): bool =
  if i >= len then false
  else if literal_at(text, len, i, needle) >= 0 then true
  else _has_from(text, len, i + 1, needle)

(* Whether the output text[0, len) is exactly whole when exact, else holds whole and also *)
fn _output_is {l:agz}{len:nat | len <= 524288}{whole_len,also_len:pos}
  (exact: bool, text: !$A.arr(byte, l, 524288), len: int len, whole: string whole_len, also: string also_len): bool =
  if exact then text_is(text, len, whole) else _has_from(text, len, 0, whole) && _has_from(text, len, 0, also)

(* A case that failed says what it saw *)
fn _report {l:agz}{len:nat | len <= 524288}{dir_len:nat}
  (good: bool, text: !$A.arr(byte, l, 524288), len: int len, dir: string dir_len, status: int, want: int): void =
  if good then ()
  else let
    val () = println! ("FAIL ", dir, ": supersede exited ", status, " (", want, " wanted), its output:")
  in print_text(text, 0, len) end

(* Runs supersede in dir with the arguments and judges it: the exit status is want; the output is
   exactly the text whole when exact, else it holds the text whole and the text also *)
fn _judge {dir_len:nat | dir_len < 200}{whole_len,also_len:pos}
  (dir: string dir_len, arguments: $L.listv($P.arg_entry), want: int, exact: bool, whole: string whole_len, also: string also_len): bool = let
  var out : $B.builder(0) = $B.create()
  val status = _supersede(dir, arguments, out)
  val @(text, len) = $B.to_arr(out)
  val output_right = _output_is(exact, text, len, whole, also)
  val good = status = want && output_right
  val () = _report(good, text, len, dir, status, want)
  val () = $A.free<byte>(text)
in good end


(* ============================================================
   The cases
   ============================================================ *)

$UNITTEST.run begin

(* A queue ref names its pull request; a base may hold a slash *)
fn test_a_queue_ref_names_its_pull_request (): bool =
  _pull_request_of("gh-readonly-queue/main/pr-886-0123456789abcdef0123456789abcdef01234567") = 886
  && _pull_request_of("gh-readonly-queue/release/2.0/pr-12-0123456789abcdef0123456789abcdef01234567") = 12
  && _pull_request_of("gh-readonly-queue/main/pr-123456789-0123456789abcdef0123456789abcdef01234567") = 123456789

(* Every other branch is not a queue ref: another branch, no base, no number, a number of ten
   digits, no dash after it, a sha of 39 digits, of 41, with a capital, another word than pr *)
fn test_other_branches_are_not_queue_refs (): bool =
  _pull_request_of("main") = ~1
  && _pull_request_of("gh-readonly-queue/pr-7-0123456789abcdef0123456789abcdef01234567") = ~1
  && _pull_request_of("gh-readonly-queue/main/pr--0123456789abcdef0123456789abcdef01234567") = ~1
  && _pull_request_of("gh-readonly-queue/main/pr-1234567890-0123456789abcdef0123456789abcdef01234567") = ~1
  && _pull_request_of("gh-readonly-queue/main/pr-7") = ~1
  && _pull_request_of("gh-readonly-queue/main/pr-7x0123456789abcdef0123456789abcdef01234567") = ~1
  && _pull_request_of("gh-readonly-queue/main/pr-7-0123456789abcdef0123456789abcdef0123456") = ~1
  && _pull_request_of("gh-readonly-queue/main/pr-7-0123456789abcdef0123456789abcdef012345678") = ~1
  && _pull_request_of("gh-readonly-queue/main/pr-7-0123456789ABCDEF0123456789abcdef01234567") = ~1
  && _pull_request_of("gh-readonly-queue/main/br-7-0123456789abcdef0123456789abcdef01234567") = ~1

(* What is not JSON, or not a list, is refused with its words *)
fn test_a_listing_that_is_not_a_list_is_refused (): bool =
  _refused("", "gh run list wrote nothing")
  && _refused("[{]", "gh run list wrote what is not JSON")
  && _refused("null", "gh run list wrote JSON that is not a list")
  && _refused("true", "gh run list wrote JSON that is not a list")
  && _refused("1", "gh run list wrote JSON that is not a list")
  && _refused("\"runs\"", "gh run list wrote JSON that is not a list")
  && _refused("{}", "gh run list wrote JSON that is not a list")

(* A run that is not an object is refused, after runs that are read too *)
fn test_a_run_that_is_not_an_object_is_refused (): bool =
  _refused("[null]", "gh run list wrote a run that is not an object")
  && _refused("[false]", "gh run list wrote a run that is not an object")
  && _refused("[1]", "gh run list wrote a run that is not an object")
  && _refused("[\"run\"]", "gh run list wrote a run that is not an object")
  && _refused("[[]]", "gh run list wrote a run that is not an object")
  && _refused("[{\"databaseId\":1,\"headBranch\":\"main\",\"headSha\":\"aaaa\",\"status\":\"queued\"},null]", "gh run list wrote a run that is not an object")

(* A run whose field is missing, or is not a string or a number, is refused; the runs after it,
   of a queue ref and not, are dropped *)
fn test_a_run_without_its_fields_is_refused (): bool =
  _refused("[{\"databaseId\":1,\"headBranch\":null,\"headSha\":\"aaaa\",\"status\":\"queued\"}]", "gh run list wrote a run without a databaseId, a headBranch, a headSha or a status of at most 4096 bytes")
  && _refused("[{\"databaseId\":1,\"headBranch\":true,\"headSha\":\"aaaa\",\"status\":\"queued\"}]", "gh run list wrote a run without a databaseId, a headBranch, a headSha or a status of at most 4096 bytes")
  && _refused("[{\"databaseId\":1,\"headBranch\":[],\"headSha\":\"aaaa\",\"status\":\"queued\"}]", "gh run list wrote a run without a databaseId, a headBranch, a headSha or a status of at most 4096 bytes")
  && _refused("[{\"databaseId\":1,\"headBranch\":{},\"headSha\":\"aaaa\",\"status\":\"queued\"}]", "gh run list wrote a run without a databaseId, a headBranch, a headSha or a status of at most 4096 bytes")
  && _refused("[{\"databaseId\":1,\"headBranch\":\"main\",\"headSha\":\"aaaa\"}]", "gh run list wrote a run without a databaseId, a headBranch, a headSha or a status of at most 4096 bytes")
  && _refused("[{\"databaseId\":1,\"headSha\":\"aaaa\",\"status\":\"queued\"},{\"databaseId\":2,\"headBranch\":\"gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"aaaa\",\"status\":\"queued\"},{\"databaseId\":3,\"headBranch\":\"main\",\"headSha\":\"aaaa\",\"status\":\"queued\"}]", "gh run list wrote a run without a databaseId, a headBranch, a headSha or a status of at most 4096 bytes")

(* A databaseId that is not 1 to 18 digits is refused *)
fn test_a_run_id_that_is_not_digits_is_refused (): bool =
  _refused("[{\"databaseId\":\"12a\",\"headBranch\":\"main\",\"headSha\":\"aaaa\",\"status\":\"queued\"}]", "gh run list wrote a run whose databaseId is not 1 to 18 digits")
  && _refused("[{\"databaseId\":\"\",\"headBranch\":\"main\",\"headSha\":\"aaaa\",\"status\":\"queued\"}]", "gh run list wrote a run whose databaseId is not 1 to 18 digits")
  && _refused("[{\"databaseId\":1234567890123456789,\"headBranch\":\"main\",\"headSha\":\"aaaa\",\"status\":\"queued\"}]", "gh run list wrote a run whose databaseId is not 1 to 18 digits")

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
    "supersede: the queued runs: gh could not list the runs: nothing is cancelled\n",
    "its standard error:\ngh stand-in: there is no gh-runs-queued.json\n")
end

(* gh could not list the runs in progress: nothing is cancelled, exit 1 *)
fn test_a_failed_listing_of_runs_in_progress_stops (): bool = let
  val dir = "build/supersede-tests/in-progress-not-listed"
  val ready = _fresh(dir,
    "[{\"databaseId\":300,\"headBranch\":\"gh-readonly-queue/main/pr-7-cccccccccccccccccccccccccccccccccccccccc\",\"headSha\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"status\":\"queued\"},{\"databaseId\":200,\"headBranch\":\"main\",\"headSha\":\"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\",\"status\":\"queued\"}]", "-")
in
  ready && _judge(dir, _arguments(PR7, GROUP_SHA), 1, false,
    "supersede: the runs in progress: gh could not list the runs: nothing is cancelled\n",
    "its standard error:\ngh stand-in: there is no gh-runs-in_progress.json\n")
end

(* A listing that is not JSON stops it, with the words of the read *)
fn test_a_listing_that_is_not_json_stops (): bool = let
  val dir = "build/supersede-tests/not-json"
  val ready = _fresh(dir, "[{]", "[]")
in
  ready && _judge(dir, _arguments(PR7, GROUP_SHA), 1, true,
    "supersede: the queued runs: gh run list wrote what is not JSON: nothing is cancelled\n", "-")
end

(* A listing of more than 524288 bytes stops it *)
fn test_a_listing_too_long_stops (): bool = let
  val dir = "build/supersede-tests/too-long"
  val ready = _fresh(dir, "-", "[]")
  val written = run_ok("dd", $L.list_vt_cons(arg_text("if=/dev/zero"), $L.list_vt_cons(_joined("of=", "build/supersede-tests/too-long/gh-runs-queued.json"),
    $L.list_vt_cons(arg_text("bs=1000"), $L.list_vt_cons(arg_text("count=600"), $L.list_vt_nil())))), false)
in
  ready && written && _judge(dir, _arguments(PR7, GROUP_SHA), 1, true,
    "supersede: the queued runs: gh run list wrote more than 524288 bytes: nothing is cancelled\n", "-")
end

(* A ref that is not a queue ref stops it before gh is called *)
fn test_a_ref_that_is_not_a_queue_ref_stops (): bool = let
  val dir = "build/supersede-tests/not-a-queue-ref"
  val ready = _fresh(dir, "-", "-")
in
  ready && _judge(dir, _arguments("main", GROUP_SHA), 1, true,
    "supersede: main is not a merge-queue ref (gh-readonly-queue/<base>/pr-<number>-<40 hex>): nothing is cancelled\n", "-")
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

end
