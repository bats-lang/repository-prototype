(* verify -- checks the archives a change adds to this repository (bats-lang/repository-prototype#1056,
   which made scripts/verify-archives.sh of #396 this program). Keyword: verify-archives.

   An archive (and its .sha256 sidecar) is a path of one to three components: at the root, in a
   package's directory, or in a namespace's package directory (wasm.bats-packages.dev/bridge/); a .bats
   source file deeper in the tree (tools/pin-audit/src/audit.bats, tests/...) is not an archive and is
   not looked at. The checks, each a line FAIL: ... and exit status 1 when refused:
   - published archives and sidecars are only ever added, never modified or removed (a published
     version never changes);
   - every added archive has its .sha256 sidecar, and the sidecar matches: the line sha256sum writes,
     the archive's SHA-256 (the sha256 package), two spaces and the archive's name;
   - every added package passes bats lock + bats check against this repository as the change leaves it;
   - no package regresses: the latest published version (sort -V order of the names, a dev1 version
     aside) of every package that passed bats check against the repository before the change still
     passes after it (so publishing an API change without its updated dependents fails here). Packages
     already failing before the change (superseded ones, say) do not block it.

   The programs it runs, with process's run forms: git (the changes, the lists of archives, a worktree
   of the base), mktemp and rm (a directory of its own for the work, removed at the end), unzip (an
   archive unpacked: the zip package reads an archive's directory, and no package of this repository
   inflates its deflated entries) and bats. A text it reads (an archive, a sidecar, the output of git) is
   read whole into a builder of 524288 bytes or refused, never cut; a path it builds is under 8192
   bytes, and a longer one is refused. *)

#include "share/atspre_staload.hats"

#use array as A
#use builder as B
#use env as E
#use list as L
#use process as P
#use result as R

staload "support.sats"

(* ============================================================
   Texts
   ============================================================ *)

(* view[i, k) then the suffix, as a builder *)
fn _place {l:agz}{n:pos}{i,k:nat | i <= k; k <= n; k - i < 8192}{sn:nat | sn < 64}
  (view: !$A.borrow(byte, l, n), i: int i, k: int k, suffix: string sn): [m:nat | m < 524288] $B.builder(m) = let
  var out : $B.builder(0) = $B.create()
  val () = put_range(view, i, k, out)
  val () = $B.bput(out, suffix)
in out end

(* front[ps, pe), the middle, a slash, rest[i, k) and the suffix, as a builder: a path in a tree *)
fn _joined {lp,lr:agz}{np,nr:pos}{ps,pe:nat | ps <= pe; pe <= np; pe - ps < 8192}{mn:nat | mn < 64}
  {i,k:nat | i <= k; k <= nr; k - i < 8192}{sn:nat | sn < 64}
  (front: !$A.borrow(byte, lp, np), ps: int ps, pe: int pe, middle: string mn,
   rest: !$A.borrow(byte, lr, nr), i: int i, k: int k, suffix: string sn): [m:nat | m < 524288] $B.builder(m) = let
  var out : $B.builder(0) = $B.create()
  val () = put_range(front, ps, pe, out)
  val () = $B.bput(out, middle)
  val () = $B.bput(out, "/")
  val () = put_range(rest, i, k, out)
  val () = $B.bput(out, suffix)
in out end

(* The builder's text as one argument *)
fn _argument {m:nat | m < 524288} (text: $B.builder(m)): $P.arg_entry = let
  val @(array, length) = $B.to_arr(text)
in @(array, length) end

(* The words and a newline, as a rope *)
fn _words {wn:nat} (words: string wn): $B.sized_rope = let
  var text : $B.sized_rope = $B.sized_rope_create()
  val () = $B.sized_rope_bput(text, words)
  val () = $B.sized_rope_put(text, 10)
in text end

(* The file at the builder's path read into out: how the read ended *)
fn _read_path {m:nat | m < 524288} (path: $B.builder(m), out: !$B.builder(0) >> $B.builder_v): read_end = let
  val @(path_array, path_len) = $B.to_arr(path)
  val @(frozen, view) = $A.freeze<byte>(path_array)
  val @(ended, _) = read_file(view, path_len, out)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in ended end

(* A refusal of the path view[i, k): FAIL:, the path, the words *)
fn _say {l:agz}{n:pos}{i,k:nat | i <= k; k <= n}{wn:nat}
  (view: !$A.borrow(byte, l, n), i: int i, k: int k, words: string wn): void = let
  val () = print! ("FAIL: ")
  val () = print_range(view, i, k)
in println! (words) end

(* Whether view[i, k) ends with the text *)
fn _ends_with {l:agz}{n:pos}{i,k:nat | i <= k; k <= n}{sn:pos}
  (view: !$A.borrow(byte, l, n), i: int i, k: int k, ending: string sn): bool = let
  val length = text_length(ending)
in
  if k - i < length then false else lit_step(view, k, k - length, ending) >= 0
end

(* The place after the last slash of view[j, k), else last *)
fun _after_slash {l:agz}{n:pos}{k:nat | k <= n}{j:nat | j <= k}{last:nat | last <= j} .<k - j>.
  (view: !$A.borrow(byte, l, n), k: int k, j: int j, last: int last): [m:nat | last <= m; m <= k] int m =
  if j >= k then last
  else if byte2int0($A.read<byte>(view, j)) = 47 then _after_slash(view, k, j + 1, j + 1)
  else _after_slash(view, k, j + 1, last)

(* ============================================================
   The order of versions
   ============================================================ *)

fn _digit (c: int): bool = c >= 48 && c <= 57

(* Whether the digits view[i, k) are less than as many digits at j *)
fun _digits_less {l:agz}{n:pos}{i,k:nat | i <= k; k <= n}{j:nat | j + (k - i) <= n} .<k - i>.
  (view: !$A.borrow(byte, l, n), i: int i, k: int k, j: int j): bool =
  if i >= k then false
  else let
    val x = byte2int0($A.read<byte>(view, i))
    val y = byte2int0($A.read<byte>(view, j))
  in
    if x <> y then x < y else _digits_less(view, i + 1, k, j + 1)
  end

(* Whether the name view[i, ae) comes before the name view[j, be) in the order of sort -V for names
   that differ in their numbers: a run of digits against a run of digits is compared as a number (the
   shorter run first, then digit by digit), any other byte as a byte, and a name that is the start of
   the other comes first *)
fun _version_less {l:agz}{n:pos}{i,ae:nat | i <= ae; ae <= n}{j,be:nat | j <= be; be <= n} .<ae - i>.
  (view: !$A.borrow(byte, l, n), i: int i, ae: int ae, j: int j, be: int be): bool =
  if i >= ae then j < be
  else if j >= be then false
  else let
    val x = byte2int0($A.read<byte>(view, i))
    val y = byte2int0($A.read<byte>(view, j))
  in
    if _digit(x) && _digit(y) then let
      val xe = class_end(view, ae, i, Class_digit())
      val ye = class_end(view, be, j, Class_digit())
    in
      if xe - i <> ye - j then xe - i < ye - j
      else if range_eq_in(view, i, xe, j) then _version_less(view, i + 1, ae, j + 1, be)
      else _digits_less(view, i, xe, j)
    end
    else if x <> y then x < y
    else _version_less(view, i + 1, ae, j + 1, be)
  end

(* Whether the archive view[i, k) is newer than the archive view[s, e): their names without .bats *)
fn _newer {l:agz}{n:pos}{i,k:nat | i <= k; k <= n}{s,e:nat | s <= e; e <= n}
  (view: !$A.borrow(byte, l, n), i: int i, k: int k, s: int s, e: int e): bool =
  if k - i < 5 then false
  else if e - s < 5 then true
  else _version_less(view, s, e - 5, i, k - 5)

(* The latest archive of the lines of listing[i, n) that is no dev1 version, from the one found so far
   at [s, e): whether there is one, and where *)
fun _latest {l:agz}{n:nat | n <= 524288}{i:nat | i <= n}{s,e:nat | s <= e; e <= n} .<n - i>.
  (listing: !$A.borrow(byte, l, 524288), n: int n, i: int i, found: bool, s: int s, e: int e)
  : [s2,e2:nat | s2 <= e2; e2 <= n] @(bool, int s2, int e2) =
  if i >= n then @(found, s, e)
  else let
    val stop = line_end(listing, n, i)
    val take =
      (if ~_ends_with(listing, i, stop, ".bats") then false
       else if _ends_with(listing, i, stop, "dev1.bats") then false
       else if ~found then true
       else _newer(listing, i, stop, s, e)): bool
  in
    if stop >= n then (if take then @(true, i, stop) else @(found, s, e))
    else if take then _latest(listing, n, stop + 1, true, i, stop)
    else _latest(listing, n, stop + 1, found, s, e)
  end

(* ============================================================
   A package checked
   ============================================================ *)

(* The program run with the arguments in the directory whose text is in the builder: whether it
   exited 0, and process's one message for how it did not, its standard output and its standard error
   among it (an empty text when it did). A package that fails at the head is reported only when it
   passed at the base, so the message is kept, not printed. *)
fn _run_reporting_in {directory_len:nat | directory_len < 524288}{program_len:nat | program_len < 524288}
  (directory: $B.builder(directory_len), program: string program_len, argv: $L.listv($P.arg_entry))
  : @(bool, $B.sized_rope) = let
  val (nul | cells) = directory_cells(directory)
  val @(frozen, view) = $A.barr_freeze(cells)
  val answer = $P.run_or_fail_in_directory_keeping_output_proved(nul | program, view, 524288, argv)
  val () = $A.cborrow_drop(frozen, view)
  val () = $A.barr_free($A.barr_thaw(frozen))
in
  case+ answer of
  | ~$R.ok(output) => let
      val () = discard_rope(output)
    in @(true, $B.sized_rope_create()) end
  | ~$R.err(failure) => @(false, $P.run_directory_failure_with_output_message(failure))
end

(* The package of the archive in the directory work[0, w), unpacked, then bats lock and bats check run
   in it against the tree places[ps, pe) and the middle: whether it passed, and what to say when not *)
fn _checked_in {lw,lp,lr:agz}{w:nat | w < 8192}{ps,pe:nat | ps <= pe; pe < 8192}{mn:nat | mn < 64}
  {nr:pos}{i,k:nat | i <= k; k <= nr; k - i < 4096}
  (work: !$A.borrow(byte, lw, 524288), w: int w,
   places: !$A.borrow(byte, lp, 524288), ps: int ps, pe: int pe, middle: string mn,
   rest: !$A.borrow(byte, lr, nr), i: int i, k: int k): @(bool, $B.sized_rope) = let
  var unpacked : $B.builder(0) = $B.create()
  val unzip_end = run_into_in(_place(work, 0, w, ""), "unzip",
    args2(arg_text("-q"), _argument(_joined(places, ps, pe, middle, rest, i, k, ""))), unpacked)
  val () = $B.builder_free(unpacked)
in
  if ~is_whole(unzip_end) then @(false, _words("it could not be unpacked (unzip, above)"))
  else let
    val @(locked, lock_report) = _run_reporting_in(_place(work, 0, w, ""), "bats",
      args3(arg_text("lock"), arg_text("--repository"), _argument(_place(places, ps, pe, middle))))
  in
    if ~locked then @(false, lock_report)
    else let
      val () = discard_rope(lock_report)
    in
      _run_reporting_in(_place(work, 0, w, ""), "bats",
        args3(arg_text("check"), arg_text("--repository"), _argument(_place(places, ps, pe, middle))))
    end
  end
end

(* The archive rest[i, k) of the tree places[ps, pe) and the middle, checked in a directory of its own
   under the work directory places[r + 1, t) *)
fn _unpacked_check {lp,lr:agz}{r,t:nat | r < t; t < 8192}{ps,pe:nat | ps <= pe; pe < 8192}{mn:nat | mn < 64}
  {nr:pos}{i,k:nat | i <= k; k <= nr; k - i < 4096}
  (places: !$A.borrow(byte, lp, 524288), r: int r, t: int t, ps: int ps, pe: int pe, middle: string mn,
   rest: !$A.borrow(byte, lr, nr), i: int i, k: int k): @(bool, $B.sized_rope) = let
  var made : $B.builder(0) = $B.create()
  val made_end = run_into("mktemp", args2(arg_text("-d"), _argument(_place(places, r + 1, t, "/pkg.XXXXXX"))), made)
  val @(made_array, made_len) = $B.to_arr(made)
  val @(made_frozen, made_view) = $A.freeze<byte>(made_array)
  val work_stop = line_end(made_view, made_len, 0)
  val answer =
    (if ~is_whole(made_end) then @(false, _words("no directory could be made to unpack it in (mktemp, above)"))
     else if work_stop < 1 then @(false, _words("no directory could be made to unpack it in (mktemp wrote no path)"))
     else if work_stop >= 8192 then @(false, _words("no directory could be made to unpack it in (mktemp wrote a path of 8192 bytes or more)"))
     else _checked_in(made_view, work_stop, places, ps, pe, middle, rest, i, k)): @(bool, $B.sized_rope)
  val () = $A.drop<byte>(made_frozen, made_view)
  val () = $A.free<byte>($A.thaw<byte>(made_frozen))
in answer end

(* ============================================================
   The changes
   ============================================================ *)

(* Every line of changes[i, c) (git diff --name-status: a status, a tab, a path) whose status is not A
   refused: whether there was none *)
fun _modified {lc:agz}{c:nat | c <= 524288}{i:nat | i <= c} .<c - i>.
  (changes: !$A.borrow(byte, lc, 524288), c: int c, i: int i, fine: bool): bool =
  if i >= c then fine
  else let
    val stop = line_end(changes, c, i)
    val tab = find_byte(changes, stop, i, 9)
    val kept =
      (if tab >= stop then true
       else if line_is(changes, i, tab, "A") then true
       else let
         val () = print! ("FAIL: ")
         val () = print_range(changes, tab + 1, stop)
         val () = print! (" is ")
         val () = print_range(changes, i, tab)
         val () = println! (": published archives are never modified or removed")
       in false end): bool
  in
    if stop >= c then fine && kept
    else _modified(changes, c, stop + 1, fine && kept)
  end

(* Whether the sidecar[0, s) is the line sha256sum writes for the archive changes[i, k) whose SHA-256
   is hash: the 64 digits, two spaces, the archive's name, and a newline or nothing *)
fn _sidecar_names {ls,lh,lc:agz}{s:nat | s <= 524288}{i,k:nat | i <= k; k <= 524288}
  (sidecar: !$A.borrow(byte, ls, 524288), s: int s, hash: !$A.borrow(byte, lh, 64),
   changes: !$A.borrow(byte, lc, 524288), i: int i, k: int k): bool = let
  val name = _after_slash(changes, k, i, i)
  val name_stop = 66 + (k - name)
in
  if name_stop > s then false
  else if ~range_eq(sidecar, 0, 64, hash, 0) then false
  else if lit_step(sidecar, s, 64, "  ") < 0 then false
  else if ~range_eq(changes, name, k, sidecar, 66) then false
  else if name_stop = s then true
  else byte2int0($A.read<byte>(sidecar, name_stop)) = 10
end

(* The archive changes[i, k) that the change adds, checked and its line written: whether it passed *)
fn _archive {lp,lc:agz}{r,t:nat | r < t; t < 8192}{i,k:nat | i <= k; k <= 524288; k - i < 4096}
  (places: !$A.borrow(byte, lp, 524288), r: int r, t: int t,
   changes: !$A.borrow(byte, lc, 524288), i: int i, k: int k): bool = let
  var sidecar : $B.builder(0) = $B.create()
  val sidecar_read = _read_path(_joined(places, 0, r, "", changes, i, k, ".sha256"), sidecar)
  val @(sidecar_array, sidecar_len) = $B.to_arr(sidecar)
in
  if ~is_whole(sidecar_read) then let
    val () = $A.free<byte>(sidecar_array)
    val () = _say(changes, i, k, " has no sidecar")
  in false end
  else let
    var archive : $B.builder(0) = $B.create()
    val archive_read = _read_path(_joined(places, 0, r, "", changes, i, k, ""), archive)
    val @(archive_array, archive_len) = $B.to_arr(archive)
    val hash = sha256_hex(archive_array, archive_len)
    val () = $A.free<byte>(archive_array)
    val @(hash_frozen, hash_view) = $A.freeze<byte>(hash)
    val @(sidecar_frozen, sidecar_view) = $A.freeze<byte>(sidecar_array)
    val matches = _sidecar_names(sidecar_view, sidecar_len, hash_view, changes, i, k)
    val () = $A.drop<byte>(sidecar_frozen, sidecar_view)
    val () = $A.free<byte>($A.thaw<byte>(sidecar_frozen))
    val () = $A.drop<byte>(hash_frozen, hash_view)
    val () = $A.free<byte>($A.thaw<byte>(hash_frozen))
  in
    if ~is_whole(archive_read) then let
      val () = _say(changes, i, k, " could not be read whole (an archive is read into 524288 bytes)")
    in false end
    else if ~matches then let
      val () = _say(changes, i, k, " does not match its sidecar")
    in false end
    else let
      val @(passed, report) = _unpacked_check(places, r, t, 0, r, "", changes, i, k)
    in
      if passed then let
        val () = discard_rope(report)
        val () = print! ("ok   ")
        val () = print_range(changes, i, k)
        val () = print_newline()
      in true end
      else let
        val () = _say(changes, i, k, " does not pass bats check against this repository")
        val () = print_rope(report)
      in false end
    end
  end
end

(* Every archive of the lines of changes[i, c) that the change adds (status A, a path ending .bats)
   checked: how many there were, and whether each passed *)
fun _added {lp,lc:agz}{r,t:nat | r < t; t < 8192}{c:nat | c <= 524288}{i:nat | i <= c} .<c - i>.
  (places: !$A.borrow(byte, lp, 524288), r: int r, t: int t,
   changes: !$A.borrow(byte, lc, 524288), c: int c, i: int i, count: int, fine: bool): @(int, bool) =
  if i >= c then @(count, fine)
  else let
    val stop = line_end(changes, c, i)
    val tab = find_byte(changes, stop, i, 9)
    val @(more, passed) =
      (if tab >= stop then @(0, true)
       else if ~line_is(changes, i, tab, "A") then @(0, true)
       else if ~_ends_with(changes, tab + 1, stop, ".bats") then @(0, true)
       else if stop - (tab + 1) >= 4096 then let
         val () = _say(changes, tab + 1, stop, " is a path of 4096 bytes or more, which verify-archives does not take")
       in @(1, false) end
       else @(1, _archive(places, r, t, changes, tab + 1, stop))): @(int, bool)
  in
    if stop >= c then @(count + more, fine && passed)
    else _added(places, r, t, changes, c, stop + 1, count + more, fine && passed)
  end

(* Whether changes[i, c) has the line A, a tab and head[hs, he): the change adds that archive *)
fun _added_line {lc,lh:agz}{c:nat | c <= 524288}{i:nat | i <= c}{hs,he:nat | hs <= he; he <= 524288} .<c - i>.
  (changes: !$A.borrow(byte, lc, 524288), c: int c, i: int i,
   head: !$A.borrow(byte, lh, 524288), hs: int hs, he: int he): bool =
  if i >= c then false
  else let
    val stop = line_end(changes, c, i)
    val same =
      (if stop - i <> 2 + (he - hs) then false
       else if lit_step(changes, stop, i, "A\t") < 0 then false
       else range_eq(head, hs, he, changes, i + 2)): bool
  in
    if same then true
    else if stop >= c then false
    else _added_line(changes, c, stop + 1, head, hs, he)
  end

(* ============================================================
   Regressions
   ============================================================ *)

(* The archives of the directory listing[ds, de) in the tree places[ps, pe) and the middle, listed by
   git into out (the tree's tracked files): how the listing ended *)
fn _archives_of {lp,ll:agz}{ps,pe:nat | ps <= pe; pe < 8192}{mn:nat | mn < 64}{ds,de:nat | ds <= de; de <= 524288; de - ds < 4096}
  (places: !$A.borrow(byte, lp, 524288), ps: int ps, pe: int pe, middle: string mn,
   listing: !$A.borrow(byte, ll, 524288), ds: int ds, de: int de, out: !$B.builder(0) >> $B.builder_v): read_end =
  run_into("git", $L.list_vt_cons(arg_text("-C"), $L.list_vt_cons(_argument(_place(places, ps, pe, middle)),
    args3(arg_text("ls-files"), arg_text("--"), arg_range(":(glob)", listing, ds, de, "/*.bats")))), out)

(* The refusal of a directory listing[ds, de) whose archives git could not list, at the head or at the
   base: a FAIL line *)
fn _unlisted {ll:agz}{ds,de:nat | ds <= de; de <= 524288}
  (listing: !$A.borrow(byte, ll, 524288), ds: int ds, de: int de): void =
  _say(listing, ds, de, ": its archives could not be listed (git ls-files, above)")

(* The refusal of a latest archive view[s, e) whose path is too long to check, at the head or at the
   base: a FAIL line *)
fn _too_long {l:agz}{n:pos}{s,e:nat | s <= e; e <= n}
  (view: !$A.borrow(byte, l, n), s: int s, e: int e): void =
  _say(view, s, e, " is a path of 4096 bytes or more, which verify-archives does not take")

(* The latest archive of the directory listing[ds, de) at the base, checked: whether it could be judged
   (a listing git could not make, or a path too long to check, is refused with its FAIL line, as at the
   head), and whether it passed before the change. A base archive that could not be unpacked or
   checked (mktemp or unzip failed, or bats lock or bats check) did not pass before, as in
   scripts/verify-archives.sh, whose base loop counted any failure of the check as a failure before. *)
fn _passed_before {lp,ll:agz}{r,t:nat | r < t; t < 8192}{ds,de:nat | ds <= de; de <= 524288; de - ds < 4096}
  (places: !$A.borrow(byte, lp, 524288), r: int r, t: int t,
   listing: !$A.borrow(byte, ll, 524288), ds: int ds, de: int de): @(bool, bool) = let
  var base_out : $B.builder(0) = $B.create()
  val base_end = _archives_of(places, r + 1, t, "/base", listing, ds, de, base_out)
  val @(base_array, base_len) = $B.to_arr(base_out)
  val @(base_frozen, base_view) = $A.freeze<byte>(base_array)
  val @(found, bs, be) = _latest(base_view, base_len, 0, false, 0, 0)
  val answer =
    (if ~is_whole(base_end) then let
       val () = _unlisted(listing, ds, de)
     in @(false, false) end
     else if ~found then @(true, false)
     else if be - bs >= 4096 then let
       val () = _too_long(base_view, bs, be)
     in @(false, false) end
     else let
       val @(base_passed, base_report) = _unpacked_check(places, r, t, r + 1, t, "/base", base_view, bs, be)
       val () = discard_rope(base_report)
     in @(true, base_passed) end): @(bool, bool)
  val () = $A.drop<byte>(base_frozen, base_view)
  val () = $A.free<byte>($A.thaw<byte>(base_frozen))
in answer end

(* The directory listing[ds, de): its latest archive at the head, unless the change adds it, checked,
   and refused when it fails and the latest at the base passed: whether it was not refused *)
fn _directory {lp,lc,ll:agz}{r,t:nat | r < t; t < 8192}{c:nat | c <= 524288}{ds,de:nat | ds <= de; de <= 524288; de - ds < 4096}
  (places: !$A.borrow(byte, lp, 524288), r: int r, t: int t,
   changes: !$A.borrow(byte, lc, 524288), c: int c,
   listing: !$A.borrow(byte, ll, 524288), ds: int ds, de: int de): bool = let
  var head_out : $B.builder(0) = $B.create()
  val head_end = _archives_of(places, 0, r, "", listing, ds, de, head_out)
  val @(head_array, head_len) = $B.to_arr(head_out)
  val @(head_frozen, head_view) = $A.freeze<byte>(head_array)
  val @(found, hs, he) = _latest(head_view, head_len, 0, false, 0, 0)
  val kept =
    (if ~is_whole(head_end) then let
       val () = _unlisted(listing, ds, de)
     in false end
     else if ~found then true
     else if _added_line(changes, c, 0, head_view, hs, he) then true
     else if he - hs >= 4096 then let
       val () = _too_long(head_view, hs, he)
     in false end
     else let
       val @(head_passed, head_report) = _unpacked_check(places, r, t, 0, r, "", head_view, hs, he)
     in
       if head_passed then let
         val () = discard_rope(head_report)
       in true end
       else let
         val @(judged, passed_before) = _passed_before(places, r, t, listing, ds, de)
       in
         if ~judged then let
           val () = discard_rope(head_report)
         in false end
         else if ~passed_before then let
           val () = discard_rope(head_report)
         in true end
         else let
           val () = _say(head_view, hs, he, " passed bats check before this change and fails after it")
           val () = print_rope(head_report)
         in false end
       end
     end): bool
  val () = $A.drop<byte>(head_frozen, head_view)
  val () = $A.free<byte>($A.thaw<byte>(head_frozen))
in kept end

(* Whether a line of listing[j, ds) is in the directory listing[ds, de) *)
fun _seen {l:agz}{n:pos}{ds,de:nat | ds <= de; de <= n}{j:nat | j <= ds} .<ds - j>.
  (listing: !$A.borrow(byte, l, n), ds: int ds, de: int de, j: int j): bool =
  if j >= ds then false
  else let
    val stop = line_end(listing, ds, j)
    val after = _after_slash(listing, stop, j, j)
    val same =
      (if after <= j then false
       else if after - 1 - j <> de - ds then false
       else range_eq_in(listing, j, after - 1, ds)): bool
  in
    if same then true
    else if stop >= ds then false
    else _seen(listing, ds, de, stop + 1)
  end

(* The directory of each line of listing[i, n) (git ls-files: an archive of this repository), once
   each, judged by _directory: whether none was refused *)
fun _directories {lp,lc,ll:agz}{r,t:nat | r < t; t < 8192}{c:nat | c <= 524288}{n:nat | n <= 524288}{i:nat | i <= n} .<n - i>.
  (places: !$A.borrow(byte, lp, 524288), r: int r, t: int t,
   changes: !$A.borrow(byte, lc, 524288), c: int c,
   listing: !$A.borrow(byte, ll, 524288), n: int n, i: int i, fine: bool): bool =
  if i >= n then fine
  else let
    val stop = line_end(listing, n, i)
    val after = _after_slash(listing, stop, i, i)
    val kept =
      (if after <= i then true
       else if after - 1 - i >= 4096 then let
         val () = _say(listing, i, stop, " is in a directory of 4096 bytes or more, which verify-archives does not take")
       in false end
       else if _seen(listing, i, after - 1, 0) then true
       else _directory(places, r, t, changes, c, listing, i, after - 1)): bool
  in
    if stop >= n then fine && kept
    else _directories(places, r, t, changes, c, listing, n, stop + 1, fine && kept)
  end

(* The base checked out at places[r + 1, t)/base, every package's latest archive judged, and the
   worktree removed: whether none regressed *)
fn _regressions {lp,lc:agz}{r,t,b:nat | r < t; t < b; b < 8192}{c:nat | c <= 524288}
  (places: !$A.borrow(byte, lp, 524288), r: int r, t: int t, b: int b,
   changes: !$A.borrow(byte, lc, 524288), c: int c): bool = let
  val added = run_ok("git", $L.list_vt_cons(arg_text("-C"), $L.list_vt_cons(_argument(_place(places, 0, r, "")),
    $L.list_vt_cons(arg_text("worktree"), $L.list_vt_cons(arg_text("add"), $L.list_vt_cons(arg_text("-q"),
    args3(arg_text("--detach"), _argument(_place(places, r + 1, t, "/base")), _argument(_place(places, t + 1, b, "")))))))))
in
  if ~added then let
    val () = println! ("FAIL: the base could not be checked out (git worktree add, above)")
  in false end
  else let
    var listing : $B.builder(0) = $B.create()
    val listed = run_into("git", $L.list_vt_cons(arg_text("-C"), $L.list_vt_cons(_argument(_place(places, 0, r, "")),
      args4(arg_text("ls-files"), arg_text("--"), arg_text(":(glob)*/*.bats"), arg_text(":(glob)*/*/*.bats")))), listing)
    val @(listing_array, listing_len) = $B.to_arr(listing)
    val @(listing_frozen, listing_view) = $A.freeze<byte>(listing_array)
    val fine =
      (if ~is_whole(listed) then let
         val () = println! ("FAIL: the archives of this repository could not be listed (git ls-files, above)")
       in false end
       else _directories(places, r, t, changes, c, listing_view, listing_len, 0, true)): bool
    val () = $A.drop<byte>(listing_frozen, listing_view)
    val () = $A.free<byte>($A.thaw<byte>(listing_frozen))
    val removed = run_ok("git", $L.list_vt_cons(arg_text("-C"), $L.list_vt_cons(_argument(_place(places, 0, r, "")),
      args4(arg_text("worktree"), arg_text("remove"), arg_text("--force"), _argument(_place(places, r + 1, t, "/base"))))))
  in fine && removed end
end

(* ============================================================
   The program
   ============================================================ *)

(* The checks, with places[0, r) the repository's top, places[r + 1, t) the work directory and
   places[t + 1, b) the base, and changes[0, c) the archives and sidecars the change touches: whether
   the change passed *)
fn _verify {lp,lc:agz}{r,t,b:nat | r < t; t < b; b < 8192}{c:nat | c <= 524288}
  (places: !$A.borrow(byte, lp, 524288), r: int r, t: int t, b: int b,
   changes: !$A.borrow(byte, lc, 524288), c: int c): bool = let
  val unchanged = _modified(changes, c, 0, true)
  val @(count, passed) = _added(places, r, t, changes, c, 0, 0, true)
  val () = if count = 0 then println! ("no archives added")
  val kept = (if count > 0 then _regressions(places, r, t, b, changes, c) else true): bool
in unchanged && passed && kept end

(* The changes listed (git diff --name-status of the base and HEAD, the archives' and sidecars' paths
   of one to three components; a git pathspec '*' crosses '/', so ':(glob)' stops each '*' at a '/'),
   checked, and the work directory removed: the exit status *)
fn _with_places {lp:agz}{r,t,b:nat | r < t; t < b; b < 8192}
  (places: !$A.borrow(byte, lp, 524288), r: int r, t: int t, b: int b): int = let
  var changes : $B.builder(0) = $B.create()
  val listed = run_into("git", $L.list_vt_cons(arg_text("-C"), $L.list_vt_cons(_argument(_place(places, 0, r, "")),
    $L.list_vt_cons(arg_text("diff"), $L.list_vt_cons(arg_text("--no-renames"), $L.list_vt_cons(arg_text("--name-status"),
    $L.list_vt_cons(_argument(_place(places, t + 1, b, "")), $L.list_vt_cons(arg_text("HEAD"), $L.list_vt_cons(arg_text("--"),
    $L.list_vt_cons(arg_text(":(glob)*.bats"), $L.list_vt_cons(arg_text(":(glob)*/*.bats"), $L.list_vt_cons(arg_text(":(glob)*/*/*.bats"),
    args3(arg_text(":(glob)*.bats.sha256"), arg_text(":(glob)*/*.bats.sha256"), arg_text(":(glob)*/*/*.bats.sha256"))))))))))))), changes)
  val @(changes_array, changes_len) = $B.to_arr(changes)
  val @(changes_frozen, changes_view) = $A.freeze<byte>(changes_array)
  val passed =
    (if ~is_whole(listed) then let
       val () = println! ("FAIL: the changes could not be listed (git diff, above)")
     in false end
     else _verify(places, r, t, b, changes_view, changes_len)): bool
  val () = $A.drop<byte>(changes_frozen, changes_view)
  val () = $A.free<byte>($A.thaw<byte>(changes_frozen))
  val removed = run_ok("rm", args3(arg_text("-rf"), arg_text("--"), _argument(_place(places, r + 1, t, ""))))
in
  if passed && removed then 0 else 1
end

(* The places of the run: the repository's top root[0, rs), the work directory made by mktemp, and the
   base args[bs, be) *)
fn _with_top {la,lr:agz}{na:pos}{bs,be:nat | bs < be; be <= na; be - bs < 4096}{rs:nat | rs < 2048}
  (args: !$A.borrow(byte, la, na), bs: int bs, be: int be, root: !$A.borrow(byte, lr, 524288), rs: int rs): int = let
  var temp_out : $B.builder(0) = $B.create()
  val temp_end = run_into("mktemp", args1(arg_text("-d")), temp_out)
  val @(temp_array, temp_len) = $B.to_arr(temp_out)
  val @(temp_frozen, temp_view) = $A.freeze<byte>(temp_array)
  val ts = line_end(temp_view, temp_len, 0)
  val status =
    (if ~is_whole(temp_end) then let
       val () = println! ("FAIL: no work directory could be made (mktemp, above)")
     in 1 end
     else if ts < 1 then let
       val () = println! ("FAIL: no work directory could be made (mktemp wrote no path)")
     in 1 end
     else if ts >= 2048 then let
       val () = println! ("FAIL: the work directory's path is of 2048 bytes or more, which verify-archives does not take")
     in 1 end
     else let
       var places : $B.builder(0) = $B.create()
       val () = put_range(root, 0, rs, places)
       val () = $B.put_newline(places)
       val () = put_range(temp_view, 0, ts, places)
       val () = $B.put_newline(places)
       val () = put_range(args, bs, be, places)
       val @(places_array, _) = $B.to_arr(places)
       val @(places_frozen, places_view) = $A.freeze<byte>(places_array)
       val answer = _with_places(places_view, rs, rs + 1 + ts, rs + 1 + ts + 1 + (be - bs))
       val () = $A.drop<byte>(places_frozen, places_view)
       val () = $A.free<byte>($A.thaw<byte>(places_frozen))
     in answer end): int
  val () = $A.drop<byte>(temp_frozen, temp_view)
  val () = $A.free<byte>($A.thaw<byte>(temp_frozen))
in status end

(* The repository's top (git rev-parse --show-toplevel), then the rest, for the base args[bs, be) *)
fn _with_base {la:agz}{na:pos}{bs,be:nat | bs < be; be <= na; be - bs < 4096}
  (args: !$A.borrow(byte, la, na), bs: int bs, be: int be): int = let
  var root_out : $B.builder(0) = $B.create()
  val root_end = run_into("git", args2(arg_text("rev-parse"), arg_text("--show-toplevel")), root_out)
  val @(root_array, root_len) = $B.to_arr(root_out)
  val @(root_frozen, root_view) = $A.freeze<byte>(root_array)
  val rs = line_end(root_view, root_len, 0)
  val status =
    (if ~is_whole(root_end) then let
       val () = println! ("FAIL: the repository's top could not be found (git rev-parse, above)")
     in 1 end
     else if rs < 1 then let
       val () = println! ("FAIL: the repository's top could not be found (git rev-parse wrote no path)")
     in 1 end
     else if rs >= 2048 then let
       val () = println! ("FAIL: the repository's path is of 2048 bytes or more, which verify-archives does not take")
     in 1 end
     else _with_top(args, bs, be, root_view, rs)): int
  val () = $A.drop<byte>(root_frozen, root_view)
  val () = $A.free<byte>($A.thaw<byte>(root_frozen))
in status end

fn _usage (): int = let
  val () = println! ("usage: verify_archives BASE (the commit the change is made on; run in the repository)")
in 2 end

(* The program: its exit status, 0 when the change passed, 1 when it was refused, 2 for arguments it
   does not take *)
#pub fn verify_run (): int

implement verify_run () = let
  val args = $A.alloc<byte>(4096)
  val count = $R.option_unwrap_or<[k:nat | k <= 4096] int k>($E.args_read(args, 4096), 0)
  val @(frozen, view) = $A.freeze<byte>(args)
  val program_end = find_byte(view, count, 0, 0)
  val status =
    (if program_end >= count then _usage()
     else let
       val base_end = find_byte(view, count, program_end + 1, 0)
     in
       if base_end + 1 <> count then _usage()
       else if base_end <= program_end + 1 then _usage()
       else _with_base(view, program_end + 1, base_end)
     end): int
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in status end
