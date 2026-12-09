(* repin_tests -- the tests of repin (bats-lang/repository-prototype#410, #411, #412, #413), run by
   `bats test` in tools/repin. The cases of the age rule, the records and the action pins
   in a text build their input in memory and compare the output byte for byte with a
   literal; `now` is a constant of each case, never the clock. The directory cases of
   `repin actions` make a directory for each case inside build/repin-tests, create and write
   the workflow and releases files there, run the driver, read the files back and read their
   permission bits (a file is made with chmod to the mode the case names). The records case
   writes and reads build/repin-tests/records.tsv, outside those directories, without
   running the driver. Nothing else is created. Keyword: repin tests. *)

#include "share/atspre_staload.hats"

#use array as A
#use arith as AR
#use builder as B
#use file as F
#use result as R

staload "actions.sats"
staload "age.sats"
staload "driver.sats"
staload "gradle.sats"
staload "gradle_driver.sats"
staload "npm.sats"
staload "npm_driver.sats"
staload "npm.sats"
staload "npm_driver.sats"
staload "pathrule.sats"
staload "fuel.sats"
staload "pathrule_driver.sats"
staload "records.sats"
staload "support.sats"
staload "version.sats"

(* ============================================================
   Comparing a rope with a literal
   ============================================================ *)

(* The length of a text *)
fn text_length {text_len:nat} (text: string text_len): int text_len = g1u2i(string1_length(text))

(* Whether the chunk's bytes[i, used) are the literal from at on *)
fun _equal_from {l:agz}{n:pos}{used:nat | used <= n}{i:nat | i <= used}{literal_len:nat}
  {at:nat | at + (used - i) <= literal_len} .<used - i>.
  (bytes: !$A.borrow(byte, l, n), used: int used, i: int i, literal: string literal_len,
   at: int at): bool =
  if i >= used then true
  else if byte2int0($A.read<byte>(bytes, i)) = char2int0(string_get_at(literal, at)) then
    _equal_from(bytes, used, i + 1, literal, at + 1)
  else false

fun _chunks_are {chunk_count:nat}{literal_len:nat}{at:nat | at <= literal_len} .<chunk_count>.
  (chunks: $B.rope_sized_list(chunk_count), literal: string literal_len,
   literal_len: int literal_len,
   at: int at): bool =
  case+ chunks of
  | ~$B.rope_sized_nil() => at = literal_len
  | ~$B.rope_sized_cons(chunk, used, rest) =>
    if at + used <= literal_len then let
      val @(frozen, view) = $A.freeze<byte>(chunk)
      val same = _equal_from(view, used, 0, literal, at)
      val () = $A.drop<byte>(frozen, view)
      val () = $A.free<byte>($A.thaw<byte>(frozen))
    in
      if same then _chunks_are(rest, literal, literal_len, at + used)
      else let val () = $B.rope_sized_list_free(rest) in false end
    end
    else let
      val () = $A.free<byte>(chunk)
      val () = $B.rope_sized_list_free(rest)
    in false end

(* Whether the rope's text is exactly the literal *)
fn _rope_is {literal_len:nat} (text: $B.sized_rope, literal: string literal_len): bool =
  _chunks_are($B.sized_rope_chunks(text), literal, text_length(literal), 0)

(* ============================================================
   The table of a records text
   ============================================================ *)

(* The table of the records, and the number of the first bad line (0 when
   there is none), compared with the expected table *)
fn _table_is {records_len,expected_len:nat | records_len < 4096}
  (records: string records_len, expected: string expected_len): bool = let
  var text : $B.builder(0) = $B.create()
  val () = $B.bput(text, records)
  val @(text_array, text_len) = $B.to_arr(text)
  val @(frozen, view) = $A.freeze<byte>(text_array)
  val table = $B.sized_rope_create()
  val bad = render_table(view, text_len, table)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in
  if bad = 0 then _rope_is(table, expected)
  else let val () = discard_rope(table) in false end
end

(* The number of the first line of the records that is not a record *)
fn _bad_line {records_len:nat | records_len < 4096} (records: string records_len): int = let
  var text : $B.builder(0) = $B.create()
  val () = $B.bput(text, records)
  val @(text_array, text_len) = $B.to_arr(text)
  val @(frozen, view) = $A.freeze<byte>(text_array)
  val table = $B.sized_rope_create()
  val bad = render_table(view, text_len, table)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
  val () = discard_rope(table)
in bad end

(* A fixed now, as seconds since the epoch: 2026-10-23 *)
fn _now (): lint = 1792800000L

fn _seconds_are {text_len:nat | text_len < 4096}
  (text: string text_len, ok: bool, value: lint): bool = let
  var builder : $B.builder(0) = $B.create()
  val () = $B.bput(builder, text)
  val @(array, used) = $B.to_arr(builder)
  val @(frozen, view) = $A.freeze<byte>(array)
  val @(parsed, parsed_value) = parse_seconds(view, 0, used)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in if ok then parsed && parsed_value = value else ~parsed end

(* Whether the writer of a status gives the words *)
fn _status_is {words_len:nat} (status: move_status, words: string words_len): bool = let
  val out = $B.sized_rope_create()
  val () = put_status(out, status)
in _rope_is(out, words) end

(* Whether the writer of an age gives the digits *)
fn _age_is {digits_len:nat} (days: int, digits: string digits_len): bool = let
  val out = $B.sized_rope_create()
  val () = put_age(out, days)
in _rope_is(out, digits) end

(* Whether the writer of an age in words gives them *)
fn _days_are {words_len:nat} (days: int, words: string words_len): bool = let
  val out = $B.sized_rope_create()
  val () = put_days(out, days)
in _rope_is(out, words) end


(* ============================================================
   The action pins: in memory
   ============================================================ *)

(* The text as an array and its length, for a borrow: the caller frees it *)
fn _text_array {text_len:nat | text_len < 4096} (text: string text_len) = let
  var builder : $B.builder(0) = $B.create()
  val () = $B.bput(builder, text)
in $B.to_arr(builder) end

(* The text rewritten (at now) by the releases: whether there is no refused line, the
   text out, the records and whether a line changed are the expected ones *)
fn _rewrite_is {text_len,releases_len:nat | text_len < 4096; releases_len < 4096}
  {out_len,records_len:nat}
  (text: string text_len, releases: string releases_len, now: lint,
   expected_text: string out_len, expected_records: string records_len,
   expected_changed: bool)
  : bool = let
  val @(text_array, text_used) = _text_array(text)
  val @(text_frozen, text_view) = $A.freeze<byte>(text_array)
  val @(releases_array, releases_used) = _text_array(releases)
  val @(releases_frozen, releases_view) = $A.freeze<byte>(releases_array)
  val out = $B.sized_rope_create()
  val records = $B.sized_rope_create()
  val @(bad, changed) =
    rewrite_actions(text_view, text_used, releases_view, releases_used, now, out, records)
  val () = $A.drop<byte>(text_frozen, text_view)
  val () = $A.free<byte>($A.thaw<byte>(text_frozen))
  val () = $A.drop<byte>(releases_frozen, releases_view)
  val () = $A.free<byte>($A.thaw<byte>(releases_frozen))
  val same_text = _rope_is(out, expected_text)
  val same_records = _rope_is(records, expected_records)
in bad = 0 && same_text && same_records && changed = expected_changed end

(* The number of the first refused line of the text *)
fn _refused_line {text_len,releases_len:nat | text_len < 4096; releases_len < 4096}
  (text: string text_len, releases: string releases_len): int = let
  val @(text_array, text_used) = _text_array(text)
  val @(text_frozen, text_view) = $A.freeze<byte>(text_array)
  val @(releases_array, releases_used) = _text_array(releases)
  val @(releases_frozen, releases_view) = $A.freeze<byte>(releases_array)
  val out = $B.sized_rope_create()
  val records = $B.sized_rope_create()
  val @(bad, _) =
    rewrite_actions(text_view, text_used, releases_view, releases_used, _now(), out, records)
  val () = $A.drop<byte>(text_frozen, text_view)
  val () = $A.free<byte>($A.thaw<byte>(text_frozen))
  val () = $A.drop<byte>(releases_frozen, releases_view)
  val () = $A.free<byte>($A.thaw<byte>(releases_frozen))
  val () = discard_rope(out)
  val () = discard_rope(records)
in bad end

(* The number of the first line of the releases that is not a release line *)
fn _bad_release {releases_len:nat | releases_len < 4096} (releases: string releases_len): int = let
  val @(releases_array, releases_used) = _text_array(releases)
  val @(releases_frozen, releases_view) = $A.freeze<byte>(releases_array)
  val bad = validate_releases(releases_view, releases_used)
  val () = $A.drop<byte>(releases_frozen, releases_view)
  val () = $A.free<byte>($A.thaw<byte>(releases_frozen))
in bad end

fn _version_ok {text_len:nat | text_len < 4096} (text: string text_len): bool = let
  val @(array, used) = _text_array(text)
  val @(frozen, view) = $A.freeze<byte>(array)
  val ok = version_ok(view, 0, used)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in ok end

(* ~1, 0 or 1 as the version first is less than, equal to or greater than second *)
fn _version_compare {first_len,second_len:nat | first_len < 4096; second_len < 4096}
  (first: string first_len, second: string second_len): int = let
  val @(first_array, first_used) = _text_array(first)
  val @(first_frozen, first_view) = $A.freeze<byte>(first_array)
  val @(second_array, second_used) = _text_array(second)
  val @(second_frozen, second_view) = $A.freeze<byte>(second_array)
  val order = version_compare(first_view, 0, first_used, second_view, 0, second_used)
  val () = $A.drop<byte>(first_frozen, first_view)
  val () = $A.free<byte>($A.thaw<byte>(first_frozen))
  val () = $A.drop<byte>(second_frozen, second_view)
  val () = $A.free<byte>($A.thaw<byte>(second_frozen))
in order end

(* ============================================================
   The action pins: files
   ============================================================ *)

fun _copy_view {l,other_loc:agz}{n:pos}{m:nat | m <= n}{capacity:pos | m <= capacity}
  {i:nat | i <= m} .<m - i>.
  (source: !$A.borrow(byte, l, n), m: int m, destination: !$A.arr(byte, other_loc, capacity),
   i: int i)
  : void =
  if i >= m then ()
  else let
    val () = $A.set<byte>(destination, i, $A.read<byte>(source, i))
  in _copy_view(source, m, destination, i + 1) end

(* The text in an array of its length and extra more bytes (zero), the size file_mkdir and
   file_open take with extra = 1 *)
fn _exact_array {text_len,extra:nat | text_len < 4096; extra <= 1; text_len + extra > 0}
  (text: string text_len, extra: int extra): [l:agz] $A.arr(byte, l, text_len + extra) = let
  val @(source, used) = _text_array(text)
  val @(frozen, view) = $A.freeze<byte>(source)
  val destination = $A.alloc<byte>(used + extra)
  val () = _copy_view(view, used, destination, 0)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in destination end

(* The directory made; it may be there already *)
fn _mkdir {path_len:nat | path_len < 300} (path: string path_len): void = let
  val array = _exact_array(path, 1)
  val @(frozen, view) = $A.freeze<byte>(array)
  val size = g1u2i(string1_length(path)) + 1
  val () = $R.discard<int><$F.io_error>($F.file_mkdir(view, size, 493))
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in () end

(* The file made (or emptied) with the content, and given the permission bits mode *)
fn _make_file {path_len,content_len:nat | path_len < 300; content_len < 4096}
  (path: string path_len, content: string content_len, mode: int): void = let
  val array = _exact_array(path, 1)
  val @(frozen, view) = $A.freeze<byte>(array)
  val size = g1u2i(string1_length(path)) + 1
  val opened = $F.file_open(view, size, $F.WriteOnly(), $F.CreateOrTruncate(), 420)
  val () =
    (case+ opened of
     | ~$R.err(_) => ()
     | ~$R.ok(fd) => let
         val length = g1u2i(string1_length(content))
         val () =
           if length > 0 then let
             val piece = _exact_array(content, 0)
             val @(piece_frozen, piece_view) = $A.freeze<byte>(piece)
             val () = (case+ $F.file_write(fd, piece_view, length) of
                       | ~$R.ok(_) => ()
                       | ~$R.err(_) => ())
             val () = $A.drop<byte>(piece_frozen, piece_view)
             val () = $A.free<byte>($A.thaw<byte>(piece_frozen))
           in () end
           else ()
         val () = $R.discard<int><$F.io_error>($F.file_close(fd))
       in () end)
  val () = $R.discard<int><$F.io_error>($F.file_chmod(view, size, mode))
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in () end

(* The file's bytes are exactly the literal *)
fn _file_is {path_len,content_len:nat | path_len < 300; content_len < 4096}
  (path: string path_len, content: string content_len): bool = let
  val @(path_array, path_used) = _text_array(path)
  val @(path_frozen, path_view) = $A.freeze<byte>(path_array)
  var text : $B.builder(0) = $B.create()
  val @(ended, _) = read_file(path_view, path_used, text)
  val @(text_array, text_used) = $B.to_arr(text)
  val @(text_frozen, text_view) = $A.freeze<byte>(text_array)
  val rope = $B.sized_rope_create()
  val () = if text_used > 0 then $B.sized_rope_copy(rope, text_view, 0, text_used) else ()
  val () = $A.drop<byte>(text_frozen, text_view)
  val () = $A.free<byte>($A.thaw<byte>(text_frozen))
  val () = $A.drop<byte>(path_frozen, path_view)
  val () = $A.free<byte>($A.thaw<byte>(path_frozen))
  val same = _rope_is(rope, content)
in (case+ ended of Read_whole() => same | _ => false) end

(* The permission bits of the file *)
fn _mode_of {path_len:nat | path_len < 300} (path: string path_len): int = let
  val array = _exact_array(path, 1)
  val @(frozen, view) = $A.freeze<byte>(array)
  val mode = (case+ $F.file_mode(view, g1u2i(string1_length(path)) + 1) of
              | ~$R.ok(bits) => bits
              | ~$R.err(_) => ~1): int
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in mode end

(* `repin actions` over the directory with the releases file at now: its status, its
   records and the words of its failures *)
fn _run {dir_len,releases_len:nat | dir_len < 300; releases_len < 300}
  (dir: string dir_len, releases: string releases_len, now: lint)
  : @(int, $B.sized_rope, $B.sized_rope) = let
  var arguments : $B.builder(0) = $B.create()
  val () = $B.bput(arguments, dir)
  val () = $B.bput(arguments, releases)
  val @(arguments_array, arguments_used) = $B.to_arr(arguments)
  val @(arguments_frozen, arguments_view) = $A.freeze<byte>(arguments_array)
  val records = $B.sized_rope_create()
  val errors = $B.sized_rope_create()
  val status = run_actions(arguments_view, 0, g1u2i(string1_length(dir)),
    g1u2i(string1_length(dir)), arguments_used, now, records, errors)
  val () = $A.drop<byte>(arguments_frozen, arguments_view)
  val () = $A.free<byte>($A.thaw<byte>(arguments_frozen))
in @(status, records, errors) end

(* `repin git-specs` over the directory with the heads file: its status, its moves and the
   words of its failures (keyword: repin git spec) *)
fn _run_git_specs {dir_len,heads_len:nat | dir_len < 300; heads_len < 300}
  (dir: string dir_len, heads: string heads_len): @(int, $B.sized_rope, $B.sized_rope) = let
  var arguments : $B.builder(0) = $B.create()
  val () = $B.bput(arguments, dir)
  val () = $B.bput(arguments, heads)
  val @(arguments_array, arguments_used) = $B.to_arr(arguments)
  val @(arguments_frozen, arguments_view) = $A.freeze<byte>(arguments_array)
  val moves = $B.sized_rope_create()
  val errors = $B.sized_rope_create()
  val status = run_git_specs(arguments_view, 0, g1u2i(string1_length(dir)),
    g1u2i(string1_length(dir)), arguments_used, moves, errors)
  val () = $A.drop<byte>(arguments_frozen, arguments_view)
  val () = $A.free<byte>($A.thaw<byte>(arguments_frozen))
in @(status, moves, errors) end

(* `repin git-spec-repositories` over the directory: its status, its lines and the words of
   its failures *)
fn _run_spec_repositories {dir_len:nat | dir_len < 300}
  (dir: string dir_len): @(int, $B.sized_rope, $B.sized_rope) = let
  var arguments : $B.builder(0) = $B.create()
  val () = $B.bput(arguments, dir)
  val @(arguments_array, arguments_used) = $B.to_arr(arguments)
  val @(arguments_frozen, arguments_view) = $A.freeze<byte>(arguments_array)
  val out = $B.sized_rope_create()
  val errors = $B.sized_rope_create()
  val status = run_git_spec_repositories(arguments_view, 0, arguments_used, out, errors)
  val () = $A.drop<byte>(arguments_frozen, arguments_view)
  val () = $A.free<byte>($A.thaw<byte>(arguments_frozen))
in @(status, out, errors) end

(* The records, written to a file and read back as `repin table` reads them, are the
   table (#410) *)
fn _records_table_is {table_len:nat | table_len < 4096}
  (records: $B.sized_rope, table: string table_len)
  : bool = let
  val () = _mkdir("build/repin-tests")
  val () = _make_file("build/repin-tests/records.tsv", "", 420)
  val @(path_array, path_used) = _text_array("build/repin-tests/records.tsv")
  val @(path_frozen, path_view) = $A.freeze<byte>(path_array)
  val written = write_rope_file(path_view, path_used, records)
  var text : $B.builder(0) = $B.create()
  val @(ended, _) = read_file(path_view, path_used, text)
  val @(text_array, text_used) = $B.to_arr(text)
  val @(text_frozen, text_view) = $A.freeze<byte>(text_array)
  val rendered = $B.sized_rope_create()
  val bad = render_table(text_view, text_used, rendered)
  val () = $A.drop<byte>(text_frozen, text_view)
  val () = $A.free<byte>($A.thaw<byte>(text_frozen))
  val () = $A.drop<byte>(path_frozen, path_view)
  val () = $A.free<byte>($A.thaw<byte>(path_frozen))
  val same = _rope_is(rendered, table)
in written && bad = 0 && same && (case+ ended of Read_whole() => true | _ => false) end

(* The records of the text rewritten by the releases *)
fn _records_of {text_len,releases_len:nat | text_len < 4096; releases_len < 4096}
  (text: string text_len, releases: string releases_len, now: lint): $B.sized_rope = let
  val @(text_array, text_used) = _text_array(text)
  val @(text_frozen, text_view) = $A.freeze<byte>(text_array)
  val @(releases_array, releases_used) = _text_array(releases)
  val @(releases_frozen, releases_view) = $A.freeze<byte>(releases_array)
  val out = $B.sized_rope_create()
  val records = $B.sized_rope_create()
  val _ = rewrite_actions(text_view, text_used, releases_view, releases_used, now, out, records)
  val () = $A.drop<byte>(text_frozen, text_view)
  val () = $A.free<byte>($A.thaw<byte>(text_frozen))
  val () = $A.drop<byte>(releases_frozen, releases_view)
  val () = $A.free<byte>($A.thaw<byte>(releases_frozen))
  val () = discard_rope(out)
in records end

(* `repin npm` over the files outdated.json, compatible.json and times.txt of the directory
   dir, with the update list written to the file updates, at now: its status and its records *)
fn _run_npm {dir_len,updates_len:nat | dir_len < 200; updates_len < 200}
  (dir: string dir_len, updates: string updates_len, now: lint): @(int, $B.sized_rope) = let
  var arguments : $B.builder(0) = $B.create()
  val () = $B.bput(arguments, dir)
  val () = $B.bput(arguments, "/outdated.json")
  val outdated_stop = $B.length(arguments)
  val () = $B.bput(arguments, dir)
  val () = $B.bput(arguments, "/compatible.json")
  val compat_stop = $B.length(arguments)
  val () = $B.bput(arguments, dir)
  val () = $B.bput(arguments, "/times.txt")
  val times_stop = $B.length(arguments)
  val () = $B.bput(arguments, updates)
  val updates_stop = $B.length(arguments)
  val @(arguments_array, arguments_used) = $B.to_arr(arguments)
  val @(arguments_frozen, arguments_view) = $A.freeze<byte>(arguments_array)
  val records = $B.sized_rope_create()
  val status = run_npm(arguments_view, 0, outdated_stop, outdated_stop, compat_stop,
    compat_stop, times_stop, times_stop, updates_stop, now, records)
  val () = $A.drop<byte>(arguments_frozen, arguments_view)
  val () = $A.free<byte>($A.thaw<byte>(arguments_frozen))
in @(status, records) end

(* A directory of fixtures, `repin npm` at now: the status is 0, and the records and the
   update list are the literals *)
fn _npm_case {dir_len,updates_len,records_len,list_len:nat | dir_len < 200; updates_len < 200;
  list_len < 4096}
  (dir: string dir_len, updates: string updates_len, now: lint,
   expected_records: string records_len, expected_list: string list_len): bool = let
  val () = _mkdir("build/repin-tests")
  val @(status, records) = _run_npm(dir, updates, now)
  val same = _rope_is(records, expected_records)
in status = 0 && same && _file_is(updates, expected_list) end

(* A planted directory whose update list is the file kept, which holds "kept": `repin npm`
   fails (status 1) and the file is as it was *)
fn _npm_fails {dir_len:nat | dir_len < 200} (dir: string dir_len, now: lint): bool = let
  val () = _mkdir("build/repin-tests")
  val () = _make_file("build/repin-tests/npm-kept.upd", "kept\n", 420)
  val @(status, records) = _run_npm(dir, "build/repin-tests/npm-kept.upd", now)
  val () = discard_rope(records)
in status = 1 && _file_is("build/repin-tests/npm-kept.upd", "kept\n") end

(* The three files of a planted directory *)
fn _plant_npm {outdated_len,compat_len,times_len:nat | outdated_len < 4096; compat_len < 4096;
  times_len < 4096}
  (outdated: string outdated_len, compat: string compat_len, times: string times_len): void = let
  val () = _mkdir("build/repin-tests")
  val () = _mkdir("build/repin-tests/npm-planted")
  val () = _make_file("build/repin-tests/npm-planted/outdated.json", outdated, 420)
  val () = _make_file("build/repin-tests/npm-planted/compatible.json", compat, 420)
  val () = _make_file("build/repin-tests/npm-planted/times.txt", times, 420)
in () end

(* The records of a fixture directory, as a table (#410) *)
fn _npm_table_is {dir_len,table_len:nat | dir_len < 200; table_len < 4096}
  (dir: string dir_len, now: lint, table: string table_len): bool = let
  val () = _mkdir("build/repin-tests")
  val @(status, records) = _run_npm(dir, "build/repin-tests/npm-table.upd", now)
  val same = _records_table_is(records, table)
in status = 0 && same end

(* The number of the first line of the times that is not a times line *)
fn _bad_times_line {times_len:nat | times_len < 4096} (times: string times_len): int = let
  var text : $B.builder(0) = $B.create()
  val () = $B.bput(text, times)
  val @(text_array, text_used) = $B.to_arr(text)
  val @(frozen, view) = $A.freeze<byte>(text_array)
  val bad = validate_times(view, text_used)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in bad end

(* ============================================================
   The repin path rule (#466): helpers
   ============================================================ *)

(* The piece written count times to the open file *)
fun _repeat {pl:agz}{pn:pos}{count:nat} .<count>.
  (fd: !$F.fd, piece: !$A.borrow(byte, pl, pn), length: int pn, count: int count): void =
  if count <= 0 then ()
  else let
    val () = (case+ $F.file_write(fd, piece, length) of
              | ~$R.ok(_) => ()
              | ~$R.err(_) => ())
  in _repeat(fd, piece, length, count - 1) end

(* The file made with the content written count times (a listing or a paths file of any
   size is made this way) *)
fn _make_repeated {path_len,content_len,count:nat | path_len < 300; content_len > 0; content_len < 4096}
  (path: string path_len, content: string content_len, count: int count): void = let
  val array = _exact_array(path, 1)
  val @(frozen, view) = $A.freeze<byte>(array)
  val size = g1u2i(string1_length(path)) + 1
  val () = _mkdir("build/repin-tests")
  val opened = $F.file_open(view, size, $F.WriteOnly(), $F.CreateOrTruncate(), 420)
  val () =
    (case+ opened of
     | ~$R.err(_) => ()
     | ~$R.ok(fd) => let
         val length = g1u2i(string1_length(content))
         val piece = _exact_array(content, 0)
         val @(piece_frozen, piece_view) = $A.freeze<byte>(piece)
         val () = _repeat(fd, piece_view, length, count)
         val () = $A.drop<byte>(piece_frozen, piece_view)
         val () = $A.free<byte>($A.thaw<byte>(piece_frozen))
         val () = $R.discard<int><$F.io_error>($F.file_close(fd))
       in () end)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in () end

(* The content appended to the file at the path, which is there *)
fn _append_text {path_len,content_len:nat | path_len < 300; content_len > 0; content_len < 4096}
  (path: string path_len, content: string content_len): void = let
  val array = _exact_array(path, 1)
  val @(frozen, view) = $A.freeze<byte>(array)
  val size = g1u2i(string1_length(path)) + 1
  val opened = $F.file_open(view, size, $F.WriteOnly(), $F.AppendExisting(), 0)
  val () =
    (case+ opened of
     | ~$R.err(_) => ()
     | ~$R.ok(fd) => let
         val length = g1u2i(string1_length(content))
         val piece = _exact_array(content, 0)
         val @(piece_frozen, piece_view) = $A.freeze<byte>(piece)
         val () = _repeat(fd, piece_view, length, 1)
         val () = $A.drop<byte>(piece_frozen, piece_view)
         val () = $A.free<byte>($A.thaw<byte>(piece_frozen))
         val () = $R.discard<int><$F.io_error>($F.file_close(fd))
       in () end)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in () end

(* `repin paths-check` on the file at the path with the fuel (base, a, b, c) at the place w
   (0 for none): its status and message are the expected ones *)
fn _paths_fuel_are {path_len,expected_len:nat | path_len < 300}{w:int | 0 <= w; w <= 10}
  {base:pos}{a,b,c:nat}
  (path: string path_len, w: int w, base: int base, a: int a, b: int b, c: int c, status: int,
   expected: string expected_len): bool = let
  val @(name_array, name_used) = _text_array(path)
  val @(frozen, view) = $A.freeze<byte>(name_array)
  val message = $B.sized_rope_create()
  val got = check_paths_with_fuel(view, 0, name_used, message, w, base, a, b, c)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
  val same = _rope_is(message, expected)
in got = status && same end

(* `repin paths-check` on the file at the path: its status and message are the expected ones *)
fn _paths_file_are {path_len,expected_len:nat | path_len < 300}
  (path: string path_len, status: int, expected: string expected_len): bool =
  _paths_fuel_are(path, 0, 1, 0, 0, 0, status, expected)

(* The paths text checked: its status and message are the expected ones *)
fn _paths_are {paths_len,expected_len:nat | paths_len < 4096}
  (paths: string paths_len, status: int, expected: string expected_len): bool = let
  val () = _mkdir("build/repin-tests")
  val () = _make_file("build/repin-tests/rule-paths.txt", paths, 420)
in _paths_file_are("build/repin-tests/rule-paths.txt", status, expected) end

(* Whether one path passes the rule, as a paths text of its own *)
fn _path_passes {path_len:nat | path_len < 4096} (path: string path_len): bool =
  _paths_are(path, 0, "")

(* `repin members-check` on the listing file, the paths file and the cap (digits), with the
   fuel (base, a, b, c) at the place w (0 for none): the status and message are the expected
   ones *)
fn _members_fuel_are {listing_len,paths_len,cap_len,expected_len:nat | listing_len < 100;
  paths_len < 100; cap_len < 100}{w:int | 0 <= w; w <= 10}{base:pos}{a,b,c:nat}
  (listing: string listing_len, paths: string paths_len, cap: string cap_len,
   w: int w, base: int base, a: int a, b: int b, c: int c, status: int,
   expected: string expected_len): bool = let
  var arguments : $B.builder(0) = $B.create()
  val () = $B.bput(arguments, listing)
  val listing_stop = $B.length(arguments)
  val () = $B.bput(arguments, paths)
  val paths_stop = $B.length(arguments)
  val () = $B.bput(arguments, cap)
  val cap_stop = $B.length(arguments)
  val @(arguments_array, arguments_used) = $B.to_arr(arguments)
  val @(frozen, view) = $A.freeze<byte>(arguments_array)
  val message = $B.sized_rope_create()
  val got = check_members_with_fuel(view, 0, listing_stop, listing_stop, paths_stop, paths_stop,
    cap_stop, message, w, base, a, b, c)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
  val same = _rope_is(message, expected)
in got = status && same end

fn _members_files_are {listing_len,paths_len,cap_len,expected_len:nat | listing_len < 100;
  paths_len < 100; cap_len < 100}
  (listing: string listing_len, paths: string paths_len, cap: string cap_len, status: int,
   expected: string expected_len): bool =
  _members_fuel_are(listing, paths, cap, 0, 1, 0, 0, 0, status, expected)

(* The tar listing text checked against the paths text and the cap (digits): the status and
   message are the expected ones *)
fn _members_are {listing_len,paths_len,cap_len,expected_len:nat | listing_len < 4096;
  paths_len < 4096; cap_len < 100}
  (listing: string listing_len, paths: string paths_len, cap: string cap_len, status: int,
   expected: string expected_len): bool = let
  val () = _mkdir("build/repin-tests")
  val () = _make_file("build/repin-tests/rule-listing.txt", listing, 420)
  val () = _make_file("build/repin-tests/rule-members-paths.txt", paths, 420)
in
  _members_files_are("build/repin-tests/rule-listing.txt",
    "build/repin-tests/rule-members-paths.txt", cap, status, expected)
end

(* The content appended count times to the file at the path, which is there *)
fn _append_repeated {path_len,content_len,count:nat | path_len < 300; content_len > 0; content_len < 4096}
  (path: string path_len, content: string content_len, count: int count): void = let
  val array = _exact_array(path, 1)
  val @(frozen, view) = $A.freeze<byte>(array)
  val size = g1u2i(string1_length(path)) + 1
  val opened = $F.file_open(view, size, $F.WriteOnly(), $F.AppendExisting(), 0)
  val () =
    (case+ opened of
     | ~$R.err(_) => ()
     | ~$R.ok(fd) => let
         val length = g1u2i(string1_length(content))
         val piece = _exact_array(content, 0)
         val @(piece_frozen, piece_view) = $A.freeze<byte>(piece)
         val () = _repeat(fd, piece_view, length, count)
         val () = $A.drop<byte>(piece_frozen, piece_view)
         val () = $A.free<byte>($A.thaw<byte>(piece_frozen))
         val () = $R.discard<int><$F.io_error>($F.file_close(fd))
       in () end)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in () end

(* A listing of one regular file `fx` whose size is lead followed by the digit text count
   times, in the file at the path *)
fn _make_sized_listing {path_len,lead_len,digit_len,count:nat | path_len < 300; lead_len < 100;
  digit_len > 0; digit_len < 100}
  (path: string path_len, lead: string lead_len, digit: string digit_len, count: int count): void = let
  val () = _make_file(path, "-rw-r--r-- 0/0 ", 420)
  val () = if text_length(lead) > 0 then _append_repeated(path, lead, 1) else ()
  val () = _append_repeated(path, digit, count)
  val () = _append_repeated(path, " 2026-10-25 23:32 fx\n", 1)
in () end

fun _put_repeat {used,count:nat | used + count <= 524288} .<count>.
  (out: !$B.builder(used) >> $B.builder(used + count), digit: int, count: int count): void =
  if count <= 0 then ()
  else let
    val () = $B.put_char(out, $AR.low_byte(digit))
  in _put_repeat(out, digit, count - 1) end

(* `repin members-check` on the two files with a cap of lead followed by the digit count
   times: its status and message are the expected ones *)
fn _members_long_cap_are {listing_len,paths_len,count,expected_len:nat | listing_len < 100;
  paths_len < 100; count <= 9000}
  (listing: string listing_len, paths: string paths_len, lead: int, digit: int, count: int count,
   status: int, expected: string expected_len): bool = let
  var arguments : $B.builder(0) = $B.create()
  val () = $B.bput(arguments, listing)
  val listing_stop = $B.length(arguments)
  val () = $B.bput(arguments, paths)
  val paths_stop = $B.length(arguments)
  val () = $B.put_char(arguments, $AR.low_byte(lead))
  val () = _put_repeat(arguments, digit, count)
  val cap_stop = $B.length(arguments)
  val @(arguments_array, arguments_used) = $B.to_arr(arguments)
  val @(frozen, view) = $A.freeze<byte>(arguments_array)
  val message = $B.sized_rope_create()
  val got = run_members_check(view, 0, listing_stop, listing_stop, paths_stop, paths_stop,
    cap_stop, message)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
  val same = _rope_is(message, expected)
in got = status && same end

(* the fuel message of every place that runs out *)
fn _fuel_is_gone_in_paths {path_len:nat | path_len < 300}{w:int | 0 <= w; w <= 10}
  (path: string path_len, w: int w): bool =
  _paths_fuel_are(path, w, 2, 0, 0, 2, 1, "::error::the stream is longer than the fuel\n")

fn _fuel_is_gone_in_members {listing_len,paths_len:nat | listing_len < 100; paths_len < 100}
  {w:int | 0 <= w; w <= 10}
  (listing: string listing_len, paths: string paths_len, w: int w): bool =
  _members_fuel_are(listing, paths, "10", w, 2, 0, 0, 2, 1,
    "::error::the stream is longer than the fuel\n")

fn _plant_five_lines (): void = let
  val () = _make_file("build/repin-tests/fuel-five.txt", "fx\nfx\nfx\nfx\nfx\n", 420)
  val () = _make_file("build/repin-tests/fuel-dir.txt", "drwxr-xr-x 0/0 0 2026-10-25 23:32 fx/\n", 420)
  val () = _make_file("build/repin-tests/fuel-fx.txt", "fx\n", 420)
  val () = _make_file("build/repin-tests/fuel-dirs.txt",
    "drwxr-xr-x 0/0 0 2026-10-25 23:32 ab/\ndrwxr-xr-x 0/0 0 2026-10-25 23:32 cd/\ndrwxr-xr-x 0/0 0 2026-10-25 23:32 ef/\ndrwxr-xr-x 0/0 0 2026-10-25 23:32 gh/\ndrwxr-xr-x 0/0 0 2026-10-25 23:32 fx/\n", 420)
  val () = _make_repeated("build/repin-tests/fuel-members.txt", "drwxr-xr-x 0/0 0 2026-10-25 23:32 fx/\n", 5)
  val () = _make_file("build/repin-tests/fuel-holds.txt",
    "-rw-r--r-- 0/0 1 2026-10-25 23:32 fx/a\n-rw-r--r-- 0/0 1 2026-10-25 23:32 fx/b\n-rw-r--r-- 0/0 1 2026-10-25 23:32 fx/c\n-rw-r--r-- 0/0 1 2026-10-25 23:32 fx/d\ndrwxr-xr-x 0/0 0 2026-10-25 23:32 fx/\n", 420)
  val () = _make_file("build/repin-tests/fuel-under-paths.txt", "ab\ncd\nef\ngh\nfx\n", 420)
  val () = _make_file("build/repin-tests/fuel-abcde.txt", "abcde\n", 420)
in () end

$UNITTEST.run begin

(* ============================================================
   The age rule
   ============================================================ *)

(* 6 days 23 hours 59 minutes 59 seconds is not a candidate *)
fn test_age_just_under_seven_days_is_not_a_candidate (): bool =
  ~is_candidate(_now(), _now() - (6L * 86400L + 23L * 3600L + 59L * 60L + 59L))

(* exactly 7 days (604800 seconds) is a candidate *)
fn test_age_exactly_seven_days_is_a_candidate (): bool =
  is_candidate(_now(), _now() - 604800L)

(* 30 days is a candidate *)
fn test_age_thirty_days_is_a_candidate (): bool =
  is_candidate(_now(), _now() - 30L * 86400L)

(* A release published at now, and one published after now, are not *)
fn test_age_zero_and_future_are_not_candidates (): bool =
  ~is_candidate(_now(), _now()) && ~is_candidate(_now(), _now() + 1L)
  && ~is_candidate(_now(), _now() + 10L * 86400L)

(* The minimum is 7 days, and the rule is the minimum *)
fn test_age_minimum_is_seven_days (): bool =
  minimum_age_seconds() = 7L * 86400L

(* Whole days, rounded down; 0 for the future *)
fn test_age_days_are_whole_days_rounded_down (): bool =
  age_days(_now(), _now() - (6L * 86400L + 86399L)) = 6
  && age_days(_now(), _now() - 604800L) = 7
  && age_days(_now(), _now() - 30L * 86400L) = 30
  && age_days(_now(), _now() - 86399L) = 0
  && age_days(_now(), _now() - 86400L) = 1
  && age_days(_now(), _now() + 5L) = 0

(* The same rule at 2^31 seconds and after: no year 2038 *)
fn test_age_after_the_year_2038 (): bool =
  is_candidate(2200000000L, 2200000000L - 604800L)
  && ~is_candidate(2200000000L, 2200000000L - 604799L)

(* ============================================================
   Whole seconds
   ============================================================ *)

fn test_seconds_one_to_twelve_digits (): bool =
  _seconds_are("0", true, 0L) && _seconds_are("1792800000", true, 1792800000L)
  && _seconds_are("999999999999", true, 999999999999L)

fn test_seconds_otherwise_are_refused (): bool =
  _seconds_are("", false, 0L) && _seconds_are("1000000000000", false, 0L)
  && _seconds_are("12a", false, 0L) && _seconds_are("-1", false, 0L)
  && _seconds_are(" 1", false, 0L) && _seconds_are("1.5", false, 0L)

(* ============================================================
   The writers of a record
   ============================================================ *)

fn test_status_words (): bool =
  _status_is(Status_moved(), "moved")
  && _status_is(Status_major_not_moved(), "major, not moved")
  && _status_is(Status_too_new(), "too new")
  && _status_is(Status_current(), "current")

fn test_age_written_as_digits_and_as_words (): bool =
  _age_is(0, "0") && _age_is(30, "30") && _days_are(1, "1 day") && _days_are(7, "7 days")

(* ============================================================
   The table
   ============================================================ *)

(* One row of each status, and one of each kind, byte for byte *)
fn test_table_one_row_of_each_status (): bool =
  _table_is(
    "action\tactions/checkout\tv4.4.0\tv4.5.0\t12\tmoved\n\
npm\t@playwright/test\t1.55.0\t2.0.0\t30\tmajor, not moved\n\
gradle\tcom.android.tools.build:gradle\t9.0.0\t9.0.1\t3\ttoo new\n\
action\tactions/setup-node\tv4.1.0\tv4.1.0\t1\tcurrent\n",
    "| Kind | Name | Old | New | Release age | Status |\n\
| --- | --- | --- | --- | --- | --- |\n\
| action | actions/checkout | v4.4.0 | v4.5.0 | 12 days | moved |\n\
| npm | @playwright/test | 1.55.0 | 2.0.0 | 30 days | major, not moved |\n\
| gradle | com.android.tools.build:gradle | 9.0.0 | 9.0.1 | 3 days | too new |\n\
| action | actions/setup-node | v4.1.0 | v4.1.0 | 1 day | current |\n")

(* A kind is a plain word: a kind a later piece brings changes nothing *)
fn test_table_any_kind_word (): bool =
  _table_is("pwa-ref\tbats-lang/pwa\ta1b2c3d\te4f5a6b\t0\tcurrent\n",
    "| Kind | Name | Old | New | Release age | Status |\n\
| --- | --- | --- | --- | --- | --- |\n\
| pwa-ref | bats-lang/pwa | a1b2c3d | e4f5a6b | 0 days | current |\n")

(* No records is the header alone; the last line needs no newline *)
fn test_table_header_alone_and_no_final_newline (): bool =
  _table_is("", "| Kind | Name | Old | New | Release age | Status |\n\
| --- | --- | --- | --- | --- | --- |\n")
  && _table_is("npm\ta\t1\t2\t7\tmoved",
    "| Kind | Name | Old | New | Release age | Status |\n\
| --- | --- | --- | --- | --- | --- |\n\
| npm | a | 1 | 2 | 7 days | moved |\n")

(* ============================================================
   What is not a record
   ============================================================ *)

fn test_bad_record_is_named_by_its_line (): bool =
  _bad_line("action\ta\t1\t2\t7\tmoved\n") = 0
  && _bad_line("action\ta\t1\t2\t7\tmoved\nnpm\tb\t1\t2\t7\tmoved\n") = 0
  && _bad_line("action\ta\t1\t2\t7\tmoved\nnpm\tb\t1\t2\t7\tnope\n") = 2
  && _bad_line("action\ta\t1\t2\t7\tmoved\nnpm\tb\t1\t2\t7\tmoved\ngradle\tc\n") = 3

fn test_bad_record_wrong_number_of_fields (): bool =
  _bad_line("action\ta\t1\t2\t7\n") = 1
  && _bad_line("action\ta\t1\t2\t7\tmoved\textra\n") = 1
  && _bad_line("\n") = 1
  && _bad_line("action\ta\t1\t2\t7\tmoved\n\naction\ta\t1\t2\t7\tmoved\n") = 2

fn test_bad_record_empty_or_unsafe_word (): bool =
  _bad_line("\ta\t1\t2\t7\tmoved\n") = 1
  && _bad_line("action\t\t1\t2\t7\tmoved\n") = 1
  && _bad_line("action\ta b\t1\t2\t7\tmoved\n") = 1
  && _bad_line("action\ta|b\t1\t2\t7\tmoved\n") = 1
  && _bad_line("action\ta\t1\t2\t7\tmoved\r\n") = 1

fn test_bad_record_age (): bool =
  _bad_line("action\ta\t1\t2\t\tmoved\n") = 1
  && _bad_line("action\ta\t1\t2\t07\tmoved\n") = 1
  && _bad_line("action\ta\t1\t2\t-1\tmoved\n") = 1
  && _bad_line("action\ta\t1\t2\t7d\tmoved\n") = 1
  && _bad_line("action\ta\t1\t2\t1234567\tmoved\n") = 1
  && _bad_line("action\ta\t1\t2\t0\tmoved\n") = 0
  && _bad_line("action\ta\t1\t2\t999999\tmoved\n") = 0

fn test_bad_record_status_words_are_exact (): bool =
  _bad_line("action\ta\t1\t2\t7\tMoved\n") = 1
  && _bad_line("action\ta\t1\t2\t7\tmajor,not moved\n") = 1
  && _bad_line("action\ta\t1\t2\t7\ttoo  new\n") = 1
  && _bad_line("action\ta\t1\t2\t7\tcurrent \n") = 1
  && _bad_line("action\ta\t1\t2\t7\t\n") = 1

(* ============================================================
   The action pins
   ============================================================ *)

(* A pin moves to the newest release of its major that is a candidate *)
fn test_actions_pin_moved_to_a_minor_of_the_same_major (): bool =
  _rewrite_is(
    "      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n",
    "actions/checkout v4.4.0 11d5960a326750d5838078e36cf38b85af677262 1790208000\n\
actions/checkout v4.5.0 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1791763200\n",
    _now(),
    "      - uses: actions/checkout@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa # v4.5.0\n",
    "action\tactions/checkout\tv4.4.0\tv4.5.0\t12\tmoved\n", true)

(* The newest release is 6 days old and is not the target: the one before it, 8 days old, is *)
fn test_actions_newest_six_days_old_the_one_before_eight_days_is_the_target (): bool =
  _rewrite_is(
    "      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n",
    "actions/checkout v4.4.0 11d5960a326750d5838078e36cf38b85af677262 1790208000\n\
actions/checkout v4.5.0 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1792108800\n\
actions/checkout v4.6.0 bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb 1792281600\n",
    _now(),
    "      - uses: actions/checkout@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa # v4.5.0\n",
    "action\tactions/checkout\tv4.4.0\tv4.5.0\t8\tmoved\n", true)

(* A pin at the 8 day old target, with a 6 day old release above it, is too new and is left *)
fn test_actions_pin_at_the_target_with_a_younger_release_is_too_new (): bool =
  _rewrite_is(
    "      - uses: actions/checkout@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa # v4.5.0\n",
    "actions/checkout v4.4.0 11d5960a326750d5838078e36cf38b85af677262 1790208000\n\
actions/checkout v4.5.0 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1792108800\n\
actions/checkout v4.6.0 bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb 1792281600\n",
    _now(),
    "      - uses: actions/checkout@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa # v4.5.0\n",
    "action\tactions/checkout\tv4.5.0\tv4.6.0\t6\ttoo new\n", false)

(* A release exactly 7 days old is a candidate *)
fn test_actions_release_exactly_seven_days_old_is_moved_to (): bool =
  _rewrite_is(
    "      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n",
    "actions/checkout v4.4.0 11d5960a326750d5838078e36cf38b85af677262 1790208000\n\
actions/checkout v4.5.0 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1792195200\n",
    _now(),
    "      - uses: actions/checkout@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa # v4.5.0\n",
    "action\tactions/checkout\tv4.4.0\tv4.5.0\t7\tmoved\n", true)

(* A release 6 days 23 hours 59 minutes 59 seconds old is not a candidate *)
fn test_actions_release_one_second_short_of_seven_days_is_too_new (): bool =
  _rewrite_is(
    "      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n",
    "actions/checkout v4.4.0 11d5960a326750d5838078e36cf38b85af677262 1790208000\n\
actions/checkout v4.5.0 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1792195201\n",
    _now(),
    "      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n",
    "action\tactions/checkout\tv4.4.0\tv4.5.0\t6\ttoo new\n", false)

(* A newer major version is not moved *)
fn test_actions_new_major_is_not_moved (): bool =
  _rewrite_is(
    "      - uses: actions/checkout@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa # v4.5.0\n",
    "actions/checkout v4.5.0 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1791763200\n\
actions/checkout v5.0.0 bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb 1791763200\n",
    _now(),
    "      - uses: actions/checkout@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa # v4.5.0\n",
    "action\tactions/checkout\tv4.5.0\tv5.0.0\t12\tmajor, not moved\n", false)

(* A minor of the same major moves although a newer major exists *)
fn test_actions_minor_still_moves_when_a_major_exists (): bool =
  _rewrite_is(
    "      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n",
    "actions/checkout v4.4.0 11d5960a326750d5838078e36cf38b85af677262 1790208000\n\
actions/checkout v4.5.0 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1791763200\n\
actions/checkout v5.0.0 bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb 1791763200\n",
    _now(),
    "      - uses: actions/checkout@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa # v4.5.0\n",
    "action\tactions/checkout\tv4.4.0\tv4.5.0\t12\tmoved\n", true)

(* A pin at the newest release is current *)
fn test_actions_current_pin_is_left (): bool =
  _rewrite_is(
    "      - uses: actions/checkout@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa # v4.5.0\n",
    "actions/checkout v4.5.0 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1792713600\n",
    _now(),
    "      - uses: actions/checkout@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa # v4.5.0\n",
    "action\tactions/checkout\tv4.5.0\tv4.5.0\t1\tcurrent\n", false)

(* A bats-lang pin is left alone, in any spelling, with no record *)
fn test_actions_bats_lang_pin_is_left_alone (): bool =
  _rewrite_is(
    "      - uses: bats-lang/bats/.github/actions/setup@\
11d5960a326750d5838078e36cf38b85af677262 # bats main, PR #287\n\
      - uses: \"bats-lang/bats@11d5960a326750d5838078e36cf38b85af677262\"\n",
    "bats-lang/bats v9.9.9 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1790208000\n",
    _now(),
    "      - uses: bats-lang/bats/.github/actions/setup@\
11d5960a326750d5838078e36cf38b85af677262 # bats main, PR #287\n\
      - uses: \"bats-lang/bats@11d5960a326750d5838078e36cf38b85af677262\"\n",
    "", false)

(* A pip git spec of a tool is left alone, whatever its owner, with no record (#885), also when
   its repository has releases in the text; the lines around it are dealt with as always *)
fn test_actions_git_spec_is_left_alone (): bool =
  _rewrite_is(
    "        run: pipx run --spec \"git+https://github.com/dev-skill-up/pitboss@\
7aee0c0cbb6c5cc58415f41344b8d49586625a4d\" pitboss plan-gate\n\
      - uses: actions/checkout@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa # v4.4.0\n",
    "dev-skill-up/pitboss v9.9.9 bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb 1790208000\n\
actions/checkout v4.4.0 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1791763200\n",
    _now(),
    "        run: pipx run --spec \"git+https://github.com/dev-skill-up/pitboss@\
7aee0c0cbb6c5cc58415f41344b8d49586625a4d\" pitboss plan-gate\n\
      - uses: actions/checkout@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa # v4.4.0\n",
    "action\tactions/checkout\tv4.4.0\tv4.4.0\t12\tcurrent\n", false)

(* A release whose tag is annotated: the releases text holds the commit, and the pin takes it *)
fn test_actions_annotated_tag_uses_the_commit_of_the_releases_text (): bool =
  _rewrite_is(
    "      - uses: github/codeql-action/init@11d5960a326750d5838078e36cf38b85af677262 # v3.1.0\n",
    "github/codeql-action v3.1.0 11d5960a326750d5838078e36cf38b85af677262 1790208000\n\
github/codeql-action v3.2.0 cccccccccccccccccccccccccccccccccccccccc 1791763200\n",
    _now(),
    "      - uses: github/codeql-action/init@cccccccccccccccccccccccccccccccccccccccc # v3.2.0\n",
    "action\tgithub/codeql-action/init\tv3.1.0\tv3.2.0\t12\tmoved\n", true)

(* The comment is replaced by the release, never doubled, and the second run changes nothing *)
fn test_actions_comment_is_replaced_never_doubled (): bool =
  _rewrite_is(
    "      -   uses:   actions/checkout@11d5960a326750d5838078e36cf38b85af677262   # v4.4.0   \n",
    "actions/checkout v4.4.0 11d5960a326750d5838078e36cf38b85af677262 1790208000\n\
actions/checkout v4.5.0 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1791763200\n",
    _now(),
    "      -   uses:   actions/checkout@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa # v4.5.0\n",
    "action\tactions/checkout\tv4.4.0\tv4.5.0\t12\tmoved\n", true)
  && _rewrite_is(
    "      - uses: actions/checkout@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa # v4.5.0\n",
    "actions/checkout v4.4.0 11d5960a326750d5838078e36cf38b85af677262 1790208000\n\
actions/checkout v4.5.0 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1791763200\n",
    _now(),
    "      - uses: actions/checkout@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa # v4.5.0\n",
    "action\tactions/checkout\tv4.5.0\tv4.5.0\t12\tcurrent\n", false)

(* The lines between the pin-rewrite markers are copied as they are, in any spelling *)
fn test_actions_lines_between_the_markers_are_untouched (): bool =
  _rewrite_is(
    "# pin-rewrite begin\n\
      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n\
      - uses: \"actions/checkout@11d5960a326750d5838078e36cf38b85af677262\"\n\
# pin-rewrite end\n\
      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n",
    "actions/checkout v4.4.0 11d5960a326750d5838078e36cf38b85af677262 1790208000\n\
actions/checkout v4.5.0 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1791763200\n",
    _now(),
    "# pin-rewrite begin\n\
      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n\
      - uses: \"actions/checkout@11d5960a326750d5838078e36cf38b85af677262\"\n\
# pin-rewrite end\n\
      - uses: actions/checkout@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa # v4.5.0\n",
    "action\tactions/checkout\tv4.4.0\tv4.5.0\t12\tmoved\n", true)

(* A last line without a newline stays without one *)
fn test_actions_text_without_final_newline_keeps_it_that_way (): bool =
  _rewrite_is(
    "      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0",
    "actions/checkout v4.4.0 11d5960a326750d5838078e36cf38b85af677262 1790208000\n\
actions/checkout v4.5.0 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1791763200\n",
    _now(),
    "      - uses: actions/checkout@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa # v4.5.0",
    "action\tactions/checkout\tv4.4.0\tv4.5.0\t12\tmoved\n", true)

(* A pin above every release is current, never moved down *)
fn test_actions_pin_is_never_moved_to_a_lower_version (): bool =
  _rewrite_is(
    "      - uses: actions/checkout@bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb # v4.6.0\n",
    "actions/checkout v4.4.0 11d5960a326750d5838078e36cf38b85af677262 1790208000\n\
actions/checkout v4.5.0 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1791763200\n",
    _now(),
    "      - uses: actions/checkout@bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb # v4.6.0\n",
    "action\tactions/checkout\tv4.6.0\tv4.6.0\t0\tcurrent\n", false)

(* A tag that is not a version tag (a prerelease) is never the target *)
fn test_actions_prerelease_tag_is_never_the_target (): bool =
  _rewrite_is(
    "      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n",
    "actions/checkout v4.4.0 11d5960a326750d5838078e36cf38b85af677262 1790208000\n\
actions/checkout v4.5.0-rc1 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1791763200\n",
    _now(),
    "      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n",
    "action\tactions/checkout\tv4.4.0\tv4.4.0\t30\tcurrent\n", false)

(* v4.10.0 is above v4.9.0 *)
fn test_actions_the_higher_number_wins_not_the_longer_text (): bool =
  _rewrite_is(
    "      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n",
    "actions/checkout v4.4.0 11d5960a326750d5838078e36cf38b85af677262 1790208000\n\
actions/checkout v4.9.0 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1790208000\n\
actions/checkout v4.10.0 bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb 1790208000\n\
actions/checkout v4.9.1 cccccccccccccccccccccccccccccccccccccccc 1790208000\n",
    _now(),
    "      - uses: actions/checkout@bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb # v4.10.0\n",
    "action\tactions/checkout\tv4.4.0\tv4.10.0\t30\tmoved\n", true)

(* A repository with no release in the text is current *)
fn test_actions_repository_with_no_release_is_current (): bool =
  _rewrite_is(
    "      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n",
    "actions/cache v3.0.0 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1790208000\n",
    _now(),
    "      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n",
    "action\tactions/checkout\tv4.4.0\tv4.4.0\t0\tcurrent\n", false)

(* The releases of the refused-spelling tests *)
fn _refused_two {text_len:nat | text_len < 4096} (text: string text_len): bool =
  _refused_line(text,
    "actions/checkout v4.4.0 11d5960a326750d5838078e36cf38b85af677262 1790208000\n") = 2

(* Other spellings of a git spec are no git spec: another scheme, another host, no owner and
   repository, and a `uses:` of a git spec are refused as any pin *)
fn test_refused_git_spec_spellings (): bool =
  _refused_two(
    "jobs:\n\
        run: pipx run --spec \"git+ssh://github.com/dev-skill-up/pitboss@\
7aee0c0cbb6c5cc58415f41344b8d49586625a4d\" pitboss\n")
  && _refused_two(
    "jobs:\n\
        run: pipx run --spec \"git+https://example.com/dev-skill-up/pitboss@\
7aee0c0cbb6c5cc58415f41344b8d49586625a4d\" pitboss\n")
  && _refused_two(
    "jobs:\n\
        run: pipx run --spec \"git+https://github.com/pitboss@\
7aee0c0cbb6c5cc58415f41344b8d49586625a4d\" pitboss\n")
  && _refused_two(
    "jobs:\n\
        run: pipx run --spec \"git+https://github.com//pitboss@\
7aee0c0cbb6c5cc58415f41344b8d49586625a4d\" pitboss\n")

(* A git spec as the value of `uses:`, another scheme (git+http:), another case, and a second pin
   after a git spec (whose own spelling is another) are refused *)
fn test_refused_git_spec_other_places (): bool =
  _refused_two(
    "jobs:\n\
      - uses: git+https://github.com/o/r@7aee0c0cbb6c5cc58415f41344b8d49586625a4d # v1.0.0\n")
  && _refused_two(
    "jobs:\n\
      - uses: \"git+https://github.com/o/r@7aee0c0cbb6c5cc58415f41344b8d49586625a4d\"\n")
  && _refused_two(
    "jobs:\n\
      - uses: 'git+https://github.com/o/r@7aee0c0cbb6c5cc58415f41344b8d49586625a4d'\n")
  && _refused_two(
    "jobs:\n\
        run: pipx run --spec \"git+http://github.com/dev-skill-up/pitboss@\
7aee0c0cbb6c5cc58415f41344b8d49586625a4d\" pitboss\n")
  && _refused_two(
    "jobs:\n\
        run: pipx run --spec \"GIT+HTTPS://github.com/dev-skill-up/pitboss@\
7aee0c0cbb6c5cc58415f41344b8d49586625a4d\" pitboss\n")
  && _refused_two(
    "jobs:\n\
        run: pipx run --spec \"git+https://github.com/a/b@7aee0c0cbb6c5cc58415f41344b8d49586625a4d\" \
--spec \"git+ssh://github.com/c/d@7aee0c0cbb6c5cc58415f41344b8d49586625a4d\" pitboss\n")

(* ============================================================
   The git specs moved to their heads (keyword: repin git spec, #982)
   ============================================================ *)

(* The text with its git specs moved by the heads: the number of the first line with no head,
   the new text, the moves and whether a line changed, each compared with the expected *)
fn _git_specs_are {text_len,heads_len:nat | text_len < 4096; heads_len < 4096}
  {out_len,moves_len:nat}
  (text: string text_len, heads: string heads_len, expected_bad: int,
   expected_text: string out_len, expected_moves: string moves_len, expected_changed: bool)
  : bool = let
  val @(text_array, text_used) = _text_array(text)
  val @(text_frozen, text_view) = $A.freeze<byte>(text_array)
  val @(heads_array, heads_used) = _text_array(heads)
  val @(heads_frozen, heads_view) = $A.freeze<byte>(heads_array)
  val out = $B.sized_rope_create()
  val moves = $B.sized_rope_create()
  val @(bad, changed) = rewrite_git_specs(text_view, text_used, heads_view, heads_used, out, moves)
  val () = $A.drop<byte>(text_frozen, text_view)
  val () = $A.free<byte>($A.thaw<byte>(text_frozen))
  val () = $A.drop<byte>(heads_frozen, heads_view)
  val () = $A.free<byte>($A.thaw<byte>(heads_frozen))
in
  if expected_bad > 0 then let
    val () = discard_rope(out)
    val () = discard_rope(moves)
  in bad = expected_bad end
  else let
    val same_text = _rope_is(out, expected_text)
    val same_moves = _rope_is(moves, expected_moves)
  in bad = 0 && same_text && same_moves && changed = expected_changed end
end

(* The repositories of the git specs of the text, compared with the expected lines *)
fn _spec_repositories_are {text_len:nat | text_len < 4096}{expected_len:nat}
  (text: string text_len, expected: string expected_len): bool = let
  val @(text_array, text_used) = _text_array(text)
  val @(text_frozen, text_view) = $A.freeze<byte>(text_array)
  val out = $B.sized_rope_create()
  val () = git_spec_repositories(text_view, text_used, out)
  val () = $A.drop<byte>(text_frozen, text_view)
  val () = $A.free<byte>($A.thaw<byte>(text_frozen))
in _rope_is(out, expected) end

(* The number of the first line of the heads that is not a head line *)
fn _bad_head {heads_len:nat | heads_len < 4096} (heads: string heads_len): int = let
  val @(heads_array, heads_used) = _text_array(heads)
  val @(heads_frozen, heads_view) = $A.freeze<byte>(heads_array)
  val bad = validate_heads(heads_view, heads_used)
  val () = $A.drop<byte>(heads_frozen, heads_view)
  val () = $A.free<byte>($A.thaw<byte>(heads_frozen))
in bad end

(* quire's two pitboss lines move to pitboss's head and the move is said for each; a `uses:`
   line, a line between the pin-rewrite markers and a line with no pin are copied *)
fn test_git_specs_move_to_the_head (): bool =
  _git_specs_are(
    "      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n\
        run: pipx run --spec \"git+https://github.com/dev-skill-up/pitboss@\
7aee0c0cbb6c5cc58415f41344b8d49586625a4d\" pitboss check-ready bats-lang/quire \"$PULL\"\n\
# pin-rewrite begin\n\
        run: pipx run --spec \"git+https://github.com/dev-skill-up/pitboss@\
7aee0c0cbb6c5cc58415f41344b8d49586625a4d\" pitboss\n\
# pin-rewrite end\n\
        run: pipx run --spec \"git+https://github.com/dev-skill-up/pitboss/sub@\
7aee0c0cbb6c5cc58415f41344b8d49586625a4d\" pitboss recheck-ready\n",
    "bats-lang/bats aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\n\
dev-skill-up/pitboss 076b703d023dd2a20aef306f992d8bbf4c2eec82\n",
    0,
    "      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n\
        run: pipx run --spec \"git+https://github.com/dev-skill-up/pitboss@\
076b703d023dd2a20aef306f992d8bbf4c2eec82\" pitboss check-ready bats-lang/quire \"$PULL\"\n\
# pin-rewrite begin\n\
        run: pipx run --spec \"git+https://github.com/dev-skill-up/pitboss@\
7aee0c0cbb6c5cc58415f41344b8d49586625a4d\" pitboss\n\
# pin-rewrite end\n\
        run: pipx run --spec \"git+https://github.com/dev-skill-up/pitboss/sub@\
076b703d023dd2a20aef306f992d8bbf4c2eec82\" pitboss recheck-ready\n",
    "dev-skill-up/pitboss dev-skill-up/pitboss 7aee0c0cbb6c5cc58415f41344b8d49586625a4d \
076b703d023dd2a20aef306f992d8bbf4c2eec82\n\
dev-skill-up/pitboss/sub dev-skill-up/pitboss 7aee0c0cbb6c5cc58415f41344b8d49586625a4d \
076b703d023dd2a20aef306f992d8bbf4c2eec82\n",
    true)

(* A spec already at its head is copied, with no move, and the text is unchanged *)
fn test_git_specs_at_the_head_are_kept (): bool =
  _git_specs_are(
    "        run: pipx run --spec \"git+https://github.com/dev-skill-up/pitboss@\
076b703d023dd2a20aef306f992d8bbf4c2eec82\" pitboss\n",
    "dev-skill-up/pitboss 076b703d023dd2a20aef306f992d8bbf4c2eec82\n",
    0,
    "        run: pipx run --spec \"git+https://github.com/dev-skill-up/pitboss@\
076b703d023dd2a20aef306f992d8bbf4c2eec82\" pitboss\n",
    "", false)

(* A spec whose repository has no head is refused by its line number; a head of another owner
   with the same repository name is not its head *)
fn test_git_specs_with_no_head_are_refused (): bool =
  _git_specs_are(
    "jobs:\n\
        run: pipx run --spec \"git+https://github.com/dev-skill-up/pitboss@\
7aee0c0cbb6c5cc58415f41344b8d49586625a4d\" pitboss\n",
    "other/pitboss 076b703d023dd2a20aef306f992d8bbf4c2eec82\n", 2, "", "", false)
  && _git_specs_are(
    "jobs:\n\
        run: pipx run --spec \"git+https://github.com/dev-skill-up/pitboss@\
7aee0c0cbb6c5cc58415f41344b8d49586625a4d\" pitboss\n",
    "dev-skill-up/pitbos 076b703d023dd2a20aef306f992d8bbf4c2eec82\n", 2, "", "", false)

(* Each spec's repository is listed, once for each spec, and a spelling that is no git spec
   (another scheme, a `uses:` line) is not *)
fn test_git_spec_repositories_are_listed (): bool =
  _spec_repositories_are(
    "        run: pipx run --spec \"git+https://github.com/dev-skill-up/pitboss@\
7aee0c0cbb6c5cc58415f41344b8d49586625a4d\" pitboss\n\
        run: pipx run --spec \"git+https://github.com/o/r/path@\
7aee0c0cbb6c5cc58415f41344b8d49586625a4d\" r\n\
        run: pipx run --spec \"git+ssh://github.com/a/b@7aee0c0cbb6c5cc58415f41344b8d49586625a4d\" b\n\
      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n\
        run: pipx run --spec \"git+https://github.com/dev-skill-up/pitboss@\
7aee0c0cbb6c5cc58415f41344b8d49586625a4d\" pitboss",
    "dev-skill-up/pitboss\no/r\ndev-skill-up/pitboss\n")

(* A heads line is `<owner>/<repo> <40 hex>` and nothing else *)
fn test_heads_lines_are_checked (): bool =
  _bad_head("a/b 076b703d023dd2a20aef306f992d8bbf4c2eec82\nc/d 076b703d023dd2a20aef306f992d8bbf4c2eec82") = 0
  && _bad_head("a/b 076b703d023dd2a20aef306f992d8bbf4c2eec82\n\n") = 2
  && _bad_head("a/b 076b703d023dd2a20aef306f992d8bbf4c2eec8\n") = 1
  && _bad_head("a/b 076b703d023dd2a20aef306f992d8bbf4c2eec82 x\n") = 1
  && _bad_head("a/b/c 076b703d023dd2a20aef306f992d8bbf4c2eec82\n") = 1
  && _bad_head("a/b 076B703d023dd2a20aef306f992d8bbf4c2eec82\n") = 1

(* A line whose ground before the token is not `[spaces][- ]uses: `: refused by the
   prefix alone. Spellings: commented out, another key before `uses:`, no space after the dash. *)
fn test_refused_prefix_spellings (): bool =
  _refused_two(
    "jobs:\n\
      # uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n")
  && _refused_two(
    "jobs:\n\
      - name: x uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n")
  && _refused_two(
    "jobs:\n\
      -uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n")

(* The sub-sites of the prefix: a bare token, a prefix shorter than `uses:`, no blank after
   `uses:`, `name:` where `uses:` goes (the span check), a word between `uses:` and the token. *)
fn test_refused_prefix_helper_cases (): bool =
  _refused_two(
    "jobs:\n\
      actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n")
  && _refused_two(
    "jobs:\n\
s: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n")
  && _refused_two(
    "jobs:\n\
      - uses:actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n")
  && _refused_two(
    "jobs:\n\
      - name: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n")
  && _refused_two(
    "jobs:\n\
      - uses: x actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n")

(* A token with a leading or a trailing slash is refused by the parts of the token alone. *)
fn test_refused_slash_cases (): bool =
  _refused_two(
    "jobs:\n\
      - uses: /actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n")
  && _refused_two(
    "jobs:\n\
      - uses: actions/checkout/@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n")

(* A token with an empty part (`actions//checkout`) is refused by the parts of the token alone. *)
fn test_refused_empty_part (): bool =
  _refused_two(
    "jobs:\n\
      - uses: actions//checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n")

(* A hash against the pin, with no blank before it, is refused by the blank test alone. *)
fn test_refused_hash_against_the_pin (): bool =
  _refused_two(
    "jobs:\n\
      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262# v4.4.0\n")

(* Blanks and nothing else after the pin: refused by the end of the line alone. *)
fn test_refused_blanks_after_the_pin (): bool =
  _refused_two(
    "jobs:\n\
      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262   \n")

(* A word where the hash goes (`P x v4.4.0`) is refused by the hash test alone. *)
fn test_refused_word_instead_of_hash (): bool =
  _refused_two(
    "jobs:\n\
      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 x v4.4.0\n")

(* `#v4.4.0`, no blank after the hash: refused by that blank test alone. *)
fn test_refused_no_space_after_hash (): bool =
  _refused_two(
    "jobs:\n\
      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 #v4.4.0\n")

(* A comment whose first byte is not of a version (`# "v4"`, `# -`) is refused. *)
fn test_refused_tag_not_a_name (): bool =
  _refused_two(
    "jobs:\n\
      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # \"v4\"\n")
  && _refused_two(
    "jobs:\n\
      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # -\n")

(* A comment that is not a version tag (`# main`) is refused by the version test alone. *)
fn test_refused_comment_not_a_version (): bool =
  _refused_two(
    "jobs:\n\
      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # main\n")

(* Text after the tag, or a carriage return, is refused by the end-of-line test alone. *)
fn test_refused_text_after_the_tag (): bool =
  _refused_two(
    "jobs:\n\
      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0 note\n")
  && _refused_two(
    "jobs:\n\
      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\r\n")

(* A double-quoted and a single-quoted value are refused (by the prefix and the rules after
   the pin together). *)
fn test_refused_quoted_values (): bool =
  _refused_two(
    "jobs:\n\
      - uses: \"actions/checkout@11d5960a326750d5838078e36cf38b85af677262\" # v4.4.0\n")
  && _refused_two(
    "jobs:\n\
      - uses: 'actions/checkout@11d5960a326750d5838078e36cf38b85af677262' # v4.4.0\n")

(* Flow style (`{uses: actions/checkout@P}`) is refused (by the prefix and the rules after
   the pin together). *)
fn test_refused_flow_style (): bool =
  _refused_two(
    "jobs:\n\
      - {uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262}\n")

(* Text after the token (`P extra # v4.4.0`) is refused (by the hash test, the blank after
   the hash, the version test and the end-of-line test together). *)
fn test_refused_text_after_the_token (): bool =
  _refused_two(
    "jobs:\n\
      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 extra # v4.4.0\n")

(* No comment after the pin is refused (by the blank test and the end of the line). *)
fn test_refused_no_comment (): bool =
  _refused_two(
    "jobs:\n\
      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262\n")

(* A releases text is lines of `owner/repo tag commit seconds` and nothing else *)
fn test_actions_releases_lines_are_validated (): bool =
  _bad_release("") = 0
  && _bad_release("a/b v1 11d5960a326750d5838078e36cf38b85af677262 5\n") = 0
  && _bad_release("a/b v1 11d5960a326750d5838078e36cf38b85af677262 5") = 0
  && _bad_release("a/b v1 11d5960a326750d5838078e36cf38b85af677262 5\n\
a/b v1 11d5960a326750d5838078e36cf38b85af677262 5\n") = 0
  && _bad_release("a/b v1 11d5960a326750d5838078e36cf38b85af677262 5\n\
bad\n") = 2
  && _bad_release("a/b v1 AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA 5\n") = 1
  && _bad_release("a/b v1 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 5\n") = 1
  && _bad_release("a/b v1 11d5960a326750d5838078e36cf38b85af677262 5x\n") = 1
  && _bad_release("a/b v1 11d5960a326750d5838078e36cf38b85af677262 1234567890123\n") = 1
  && _bad_release("a/b v1 11d5960a326750d5838078e36cf38b85af677262 5\n\
\n\
a/b v1 11d5960a326750d5838078e36cf38b85af677262 5\n") = 2
  && _bad_release("a/b/c v1 11d5960a326750d5838078e36cf38b85af677262 5\n") = 1
  && _bad_release("a/b v1 11d5960a326750d5838078e36cf38b85af677262 5 6\n") = 1
  && _bad_release("a/b  v1 11d5960a326750d5838078e36cf38b85af677262 5\n") = 1
  && _bad_release("ab v1 11d5960a326750d5838078e36cf38b85af677262 5\n") = 1

(* A version tag is an optional v and one to eight numbers of one to nine digits *)
fn test_actions_version_tags (): bool =
  _version_ok("v4") && _version_ok("4.4.0") && _version_ok("v4.4.0") && _version_ok("v1.2.3.4")
  && _version_ok("v123456789.0") && ~_version_ok("") && ~_version_ok("v") && ~_version_ok("v4.")
  && ~_version_ok("v4..1") && ~_version_ok("v4.5.0-rc1") && ~_version_ok("v1234567890")
  && ~_version_ok("vv4") && ~_version_ok("main") && ~_version_ok("v1.2.3.4.5.6.7.8.9")
  && _version_ok("v1.2.3.4.5.6.7.8")

(* Versions compare number by number, a missing number being 0 *)
fn test_actions_versions_compare_by_number (): bool =
  _version_compare("v4.4.0", "v4.5.0") = ~1 && _version_compare("v4.5.0", "v4.4.0") = 1
  && _version_compare("4.4.0", "v4.4.0") = 0 && _version_compare("v4", "v4.0.0") = 0
  && _version_compare("v4.10.0", "v4.9.9") = 1 && _version_compare("v1.2.3.4", "v1.2.3") = 1
  && _version_compare("v1.2.3", "v1.2.3.4") = ~1 && _version_compare("v1.2.3.0", "v1.2.3") = 0
  && _version_compare("v5", "v4.99.99") = 1

(* The records of one row of each status, written to a file and read back as `repin table`
   reads them, are the table of #410 byte for byte *)
fn test_actions_records_are_the_table (): bool =
  _records_table_is(
    _records_of(
      "      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n\
      - uses: actions/setup-node@dddddddddddddddddddddddddddddddddddddddd # v4.0.0\n\
      - uses: actions/cache@eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee # v3.1.0\n\
      - uses: actions/upload-artifact@cccccccccccccccccccccccccccccccccccccccc # v4.1.0\n",
      "actions/checkout v4.4.0 11d5960a326750d5838078e36cf38b85af677262 1790208000\n\
actions/checkout v4.5.0 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1791763200\n\
actions/setup-node v4.0.0 dddddddddddddddddddddddddddddddddddddddd 1790208000\n\
actions/setup-node v5.0.0 bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb 1790208000\n\
actions/cache v3.1.0 eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee 1790208000\n\
actions/cache v3.2.0 ffffffffffffffffffffffffffffffffffffffff 1792540800\n\
actions/upload-artifact v4.1.0 cccccccccccccccccccccccccccccccccccccccc 1792713600\n",
      _now()),
    "| Kind | Name | Old | New | Release age | Status |\n\
| --- | --- | --- | --- | --- | --- |\n\
| action | actions/checkout | v4.4.0 | v4.5.0 | 12 days | moved |\n\
| action | actions/setup-node | v4.0.0 | v5.0.0 | 30 days | major, not moved |\n\
| action | actions/cache | v3.1.0 | v3.2.0 | 3 days | too new |\n\
| action | actions/upload-artifact | v4.1.0 | v4.1.0 | 1 day | current |\n")

(* A directory with one refused file writes no file at all, not even the one that moves *)
fn test_actions_a_refused_file_leaves_every_file_as_it_was (): bool = let
  val () = _mkdir("build/repin-tests")
  val () = _mkdir("build/repin-tests/refused")
  val () = _mkdir("build/repin-tests/refused/workflows")
  val moving = "      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n"
  val refused =
      "      - uses: \"actions/checkout@11d5960a326750d5838078e36cf38b85af677262\" # v4.4.0\n"
  val () = _make_file("build/repin-tests/refused/workflows/a.yml", moving, 420)
  val () = _make_file("build/repin-tests/refused/workflows/b.yml", refused, 420)
  val () = _make_file("build/repin-tests/refused/releases.txt",
    "actions/checkout v4.4.0 11d5960a326750d5838078e36cf38b85af677262 1790208000\n\
actions/checkout v4.5.0 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1791763200\n", 420)
  val @(status, records, errors) = _run("build/repin-tests/refused/workflows",
      "build/repin-tests/refused/releases.txt", _now())
  val () = discard_rope(records)
  val errors_ok = _rope_is(errors, "repin: refused, not a plain uses line of a pin: \
build/repin-tests/refused/workflows/b.yml:1: \
      - uses: \"actions/checkout@11d5960a326750d5838078e36cf38b85af677262\" # v4.4.0\n")
in
  status = 1 && errors_ok
  && _file_is("build/repin-tests/refused/workflows/a.yml", moving)
  && _file_is("build/repin-tests/refused/workflows/b.yml", refused)
end

(* The files .yml and .yaml are rewritten in place with their permission bits, the others
   are not read, and the records come in the order of the file names *)
fn test_actions_files_are_rewritten_in_place (): bool = let
  val () = _mkdir("build/repin-tests")
  val () = _mkdir("build/repin-tests/moved")
  val () = _mkdir("build/repin-tests/moved/workflows")
  val moving = "      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n"
  val current = "      - uses: actions/checkout@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa # v4.5.0\n"
  val () = _make_file("build/repin-tests/moved/workflows/a.yml", moving, 493)
  val () = _make_file("build/repin-tests/moved/workflows/b.yml", current, 420)
  val () = _make_file("build/repin-tests/moved/workflows/c.yaml", moving, 420)
  val () = _make_file("build/repin-tests/moved/workflows/notes.txt", moving, 420)
  val () = _make_file("build/repin-tests/moved/releases.txt",
    "actions/checkout v4.4.0 11d5960a326750d5838078e36cf38b85af677262 1790208000\n\
actions/checkout v4.5.0 aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 1791763200\n", 420)
  val @(status, records, errors) = _run("build/repin-tests/moved/workflows",
      "build/repin-tests/moved/releases.txt", _now())
  val errors_ok = _rope_is(errors, "")
  val records_ok = _rope_is(records,
    "action\tactions/checkout\tv4.4.0\tv4.5.0\t12\tmoved\n\
action\tactions/checkout\tv4.5.0\tv4.5.0\t12\tcurrent\n\
action\tactions/checkout\tv4.4.0\tv4.5.0\t12\tmoved\n")
in
  status = 0 && errors_ok && records_ok && _file_is("build/repin-tests/moved/workflows/a.yml",
      "      - uses: actions/checkout@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa # v4.5.0\n")
  && _mode_of("build/repin-tests/moved/workflows/a.yml") = 493
  && _file_is("build/repin-tests/moved/workflows/b.yml", current)
  && _file_is("build/repin-tests/moved/workflows/c.yaml",
      "      - uses: actions/checkout@aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa # v4.5.0\n")
  && _file_is("build/repin-tests/moved/workflows/notes.txt", moving)
end

(* A releases file with a line that is not a release writes nothing *)
fn test_actions_bad_releases_file_writes_nothing (): bool = let
  val () = _mkdir("build/repin-tests")
  val () = _mkdir("build/repin-tests/bad-releases")
  val () = _mkdir("build/repin-tests/bad-releases/workflows")
  val moving = "      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n"
  val () = _make_file("build/repin-tests/bad-releases/workflows/a.yml", moving, 420)
  val () = _make_file("build/repin-tests/bad-releases/releases.txt", "actions/checkout v4.5.0\n",
      420)
  val @(status, records, errors) = _run("build/repin-tests/bad-releases/workflows",
      "build/repin-tests/bad-releases/releases.txt", _now())
  val () = discard_rope(records)
  val errors_ok = _rope_is(errors, "repin: line 1 of the releases is not a release\n")
in
  status = 1 && errors_ok
  && _file_is("build/repin-tests/bad-releases/workflows/a.yml", moving)
end

(* A directory or a releases file that is not there is a failure *)
fn test_actions_missing_directory_and_missing_releases_fail (): bool = let
  val () = _mkdir("build/repin-tests")
  val () = _mkdir("build/repin-tests/missing")
  val () = _make_file("build/repin-tests/missing/releases.txt", "", 420)
  val @(no_directory, records, directory_errors) = _run("build/repin-tests/missing/nowhere",
      "build/repin-tests/missing/releases.txt", _now())
  val () = discard_rope(records)
  val () = _mkdir("build/repin-tests/missing/workflows")
  val @(no_releases, records2, releases_errors) = _run("build/repin-tests/missing/workflows",
      "build/repin-tests/missing/absent.txt", _now())
  val () = discard_rope(records2)
  val directory_ok = _rope_is(directory_errors, "repin: cannot read the workflow directory: not found\n")
  val releases_ok = _rope_is(releases_errors, "repin: cannot read the releases: not found\n")
in no_directory = 1 && directory_ok && no_releases = 1 && releases_ok end

(* A releases file over 524288 bytes is said and writes nothing *)
fn test_actions_releases_over_the_bound_fail (): bool = let
  val () = _mkdir("build/repin-tests")
  val () = _mkdir("build/repin-tests/long-releases")
  val () = _mkdir("build/repin-tests/long-releases/workflows")
  val () = _make_file("build/repin-tests/long-releases/releases.txt", "", 420)
  val () = _append_repeated("build/repin-tests/long-releases/releases.txt", "xxxxxxxx", 65537)
  val @(status, records, errors) = _run("build/repin-tests/long-releases/workflows",
      "build/repin-tests/long-releases/releases.txt", _now())
  val () = discard_rope(records)
  val errors_ok = _rope_is(errors, "repin: the releases file is over 524288 bytes\n")
in status = 1 && errors_ok end

(* The git specs of a directory move to their heads in place, the moves are said and a file
   with nothing to move is left; the repositories are listed (keyword: repin git spec, #982) *)
fn test_git_specs_directory_moves_and_lists (): bool = let
  val () = _mkdir("build/repin-tests")
  val () = _mkdir("build/repin-tests/specs")
  val () = _mkdir("build/repin-tests/specs/workflows")
  val spec = "        run: pipx run --spec \"git+https://github.com/dev-skill-up/pitboss@\
7aee0c0cbb6c5cc58415f41344b8d49586625a4d\" pitboss\n"
  val plain = "      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0\n"
  val () = _make_file("build/repin-tests/specs/workflows/a.yml", spec, 420)
  val () = _make_file("build/repin-tests/specs/workflows/b.yaml", plain, 420)
  val () = _make_file("build/repin-tests/specs/heads.txt",
    "dev-skill-up/pitboss 076b703d023dd2a20aef306f992d8bbf4c2eec82\n", 420)
  val @(listed, repositories, list_errors) = _run_spec_repositories("build/repin-tests/specs/workflows")
  val repositories_ok = _rope_is(repositories, "dev-skill-up/pitboss\n")
  val list_errors_ok = _rope_is(list_errors, "")
  val @(status, moves, errors) = _run_git_specs("build/repin-tests/specs/workflows",
      "build/repin-tests/specs/heads.txt")
  val errors_ok = _rope_is(errors, "")
  val moves_ok = _rope_is(moves, "dev-skill-up/pitboss dev-skill-up/pitboss \
7aee0c0cbb6c5cc58415f41344b8d49586625a4d 076b703d023dd2a20aef306f992d8bbf4c2eec82\n")
in
  listed = 0 && repositories_ok && list_errors_ok && status = 0 && errors_ok && moves_ok
  && _file_is("build/repin-tests/specs/workflows/a.yml",
    "        run: pipx run --spec \"git+https://github.com/dev-skill-up/pitboss@\
076b703d023dd2a20aef306f992d8bbf4c2eec82\" pitboss\n")
  && _file_is("build/repin-tests/specs/workflows/b.yaml", plain)
end

(* A git spec whose repository has no head is said with its file, line number and line, and
   no file is written, not even one that would move *)
fn test_git_specs_directory_with_no_head_writes_nothing (): bool = let
  val () = _mkdir("build/repin-tests")
  val () = _mkdir("build/repin-tests/headless")
  val () = _mkdir("build/repin-tests/headless/workflows")
  val moving = "        run: pipx run --spec \"git+https://github.com/dev-skill-up/pitboss@\
7aee0c0cbb6c5cc58415f41344b8d49586625a4d\" pitboss\n"
  val headless = "jobs:\n        run: pipx run --spec \"git+https://github.com/other/tool@\
7aee0c0cbb6c5cc58415f41344b8d49586625a4d\" tool\n"
  val () = _make_file("build/repin-tests/headless/workflows/a.yml", moving, 420)
  val () = _make_file("build/repin-tests/headless/workflows/b.yml", headless, 420)
  val () = _make_file("build/repin-tests/headless/heads.txt",
    "dev-skill-up/pitboss 076b703d023dd2a20aef306f992d8bbf4c2eec82\n", 420)
  val @(status, moves, errors) = _run_git_specs("build/repin-tests/headless/workflows",
      "build/repin-tests/headless/heads.txt")
  val () = discard_rope(moves)
  val errors_ok = _rope_is(errors, "repin: no head for the repository of this git spec (give it a line of HEADS): \
build/repin-tests/headless/workflows/b.yml:2: \
        run: pipx run --spec \"git+https://github.com/other/tool@\
7aee0c0cbb6c5cc58415f41344b8d49586625a4d\" tool\n")
in
  status = 1 && errors_ok
  && _file_is("build/repin-tests/headless/workflows/a.yml", moving)
  && _file_is("build/repin-tests/headless/workflows/b.yml", headless)
end

(* A workflow file that cannot be read (a directory named as one) and one over 524288 bytes
   are each said with their path, and nothing is written *)
fn test_git_specs_unreadable_and_long_workflow_files_fail (): bool = let
  val () = _mkdir("build/repin-tests")
  val () = _mkdir("build/repin-tests/unreadable")
  val () = _mkdir("build/repin-tests/unreadable/workflows")
  val () = _mkdir("build/repin-tests/unreadable/workflows/d.yml")
  val () = _mkdir("build/repin-tests/long-file")
  val () = _mkdir("build/repin-tests/long-file/workflows")
  val () = _make_file("build/repin-tests/long-file/workflows/a.yml", "", 420)
  val () = _append_repeated("build/repin-tests/long-file/workflows/a.yml", "xxxxxxxx", 65537)
  val () = _make_file("build/repin-tests/unreadable/heads.txt",
    "dev-skill-up/pitboss 076b703d023dd2a20aef306f992d8bbf4c2eec82\n", 420)
  val @(unreadable_status, unreadable_moves, unreadable_errors) =
    _run_git_specs("build/repin-tests/unreadable/workflows", "build/repin-tests/unreadable/heads.txt")
  val () = discard_rope(unreadable_moves)
  val @(long_status, long_moves, long_errors) =
    _run_git_specs("build/repin-tests/long-file/workflows", "build/repin-tests/unreadable/heads.txt")
  val () = discard_rope(long_moves)
  val unreadable_ok = _rope_is(unreadable_errors,
    "repin: cannot read build/repin-tests/unreadable/workflows/d.yml: a read of it failed\n")
  val long_ok = _rope_is(long_errors,
    "repin: over 524288 bytes: build/repin-tests/long-file/workflows/a.yml\n")
in unreadable_status = 1 && unreadable_ok && long_status = 1 && long_ok end

(* The text of a rope reaches standard error and a range reaches standard output (each a
   newline here, so the test's own output is unchanged but for a blank line) *)
fn test_texts_are_printed_to_each_stream (): bool = let
  val text = $B.sized_rope_create()
  val () = $B.sized_rope_bput(text, "\n")
  val () = print_rope_error(text)
  val @(newline_array, newline_used) = _text_array("\n")
  val @(newline_frozen, newline_view) = $A.freeze<byte>(newline_array)
  val () = print_range(newline_view, 0, 1)
  val () = $A.drop<byte>(newline_frozen, newline_view)
  val () = $A.free<byte>($A.thaw<byte>(newline_frozen))
in newline_used = 1 end

(* A heads file that is not head lines, is not there or is over 524288 bytes is said, and
   nothing is written *)
fn test_git_specs_bad_heads_files_fail (): bool = let
  val () = _mkdir("build/repin-tests")
  val () = _mkdir("build/repin-tests/bad-heads")
  val () = _mkdir("build/repin-tests/bad-heads/workflows")
  val moving = "        run: pipx run --spec \"git+https://github.com/dev-skill-up/pitboss@\
7aee0c0cbb6c5cc58415f41344b8d49586625a4d\" pitboss\n"
  val () = _make_file("build/repin-tests/bad-heads/workflows/a.yml", moving, 420)
  val () = _make_file("build/repin-tests/bad-heads/short.txt", "dev-skill-up/pitboss 076b703d\n", 420)
  val () = _make_file("build/repin-tests/bad-heads/long.txt", "", 420)
  val () = _append_repeated("build/repin-tests/bad-heads/long.txt", "xxxxxxxx", 65537)
  val @(short_status, short_moves, short_errors) = _run_git_specs("build/repin-tests/bad-heads/workflows",
      "build/repin-tests/bad-heads/short.txt")
  val () = discard_rope(short_moves)
  val @(absent_status, absent_moves, absent_errors) = _run_git_specs("build/repin-tests/bad-heads/workflows",
      "build/repin-tests/bad-heads/absent.txt")
  val () = discard_rope(absent_moves)
  val @(long_status, long_moves, long_errors) = _run_git_specs("build/repin-tests/bad-heads/workflows",
      "build/repin-tests/bad-heads/long.txt")
  val () = discard_rope(long_moves)
  val short_ok = _rope_is(short_errors, "repin: line 1 of the heads is not `<owner>/<repo> <40 hex>`\n")
  val absent_ok = _rope_is(absent_errors, "repin: cannot read the heads: not found\n")
  val long_ok = _rope_is(long_errors, "repin: the heads file is over 524288 bytes\n")
in
  short_status = 1 && short_ok && absent_status = 1 && absent_ok && long_status = 1 && long_ok
  && _file_is("build/repin-tests/bad-heads/workflows/a.yml", moving)
end


(* ============================================================
   The npm dependencies
   ============================================================ *)

(* In real pnpm output (tests/npm, see its README): semver 7.0.0 with ^7.0.0 moves to the
   newest 7.x, a minor *)
fn test_npm_in_range_minor_is_moved (): bool =
  _npm_case("tests/npm/semver-minor", "build/repin-tests/npm-minor.upd", _now(),
    "npm\tsemver\t7.0.0\t7.8.5\t126\tmoved\n", "semver@7.8.5\n")

(* semver 7.8.4 with ~7.8.0 moves to 7.8.5, a patch *)
fn test_npm_in_range_patch_is_moved (): bool =
  _npm_case("tests/npm/semver-patch", "build/repin-tests/npm-patch.upd", _now(),
    "npm\tsemver\t7.8.4\t7.8.5\t126\tmoved\n", "semver@7.8.5\n")

(* psl 1.15.0, the newest, is 6 days old, and 1.14.0 before it 9 days (9.5): 1.14.0 is the
   target and the status is moved *)
fn test_npm_newest_six_days_old_the_one_before_nine_days_is_the_target (): bool =
  _npm_case("tests/npm/psl-old", "build/repin-tests/npm-six.upd", 1733134564L + 6L * 86400L,
    "npm\tpsl\t1.13.0\t1.14.0\t9\tmoved\n", "psl@1.14.0\n")

(* the newest exactly 7 days old is moved to *)
fn test_npm_candidate_exactly_seven_days_old_is_moved (): bool =
  _npm_case("tests/npm/psl-old", "build/repin-tests/npm-seven.upd", 1733134564L + 604800L,
    "npm\tpsl\t1.13.0\t1.15.0\t7\tmoved\n", "psl@1.15.0\n")

(* one second short of 7 days (6 days 23 hours 59 minutes 59 seconds): the one before it *)
fn test_npm_candidate_one_second_short_of_seven_days_is_not_the_target (): bool =
  _npm_case("tests/npm/psl-old", "build/repin-tests/npm-short.upd", 1733134564L + 604799L,
    "npm\tpsl\t1.13.0\t1.14.0\t10\tmoved\n", "psl@1.14.0\n")

(* psl at 1.14.0 whose only newer version is 6 days old: too new, nothing to update *)
fn test_npm_only_newer_version_under_seven_days_is_too_new (): bool =
  _npm_case("tests/npm/psl-last", "build/repin-tests/npm-young.upd", 1733134564L + 6L * 86400L,
    "npm\tpsl\t1.14.0\t1.15.0\t6\ttoo new\n", "")

(* typescript 6.0.2 with ^6.0.0: 7.0.2 is a major and is not moved, 6.0.3 is still moved to *)
fn test_npm_major_is_not_moved_while_the_patch_of_the_major_is (): bool =
  _npm_case("tests/npm/typescript", "build/repin-tests/npm-typescript.upd", _now(),
    "npm\ttypescript\t6.0.2\t6.0.3\t190\tmoved\nnpm\ttypescript\t6.0.2\t7.0.2\t107\tmajor, not moved\n",
    "typescript@6.0.3\n")

(* semver 7.5.4 with ~7.5.0 is at the end of its range, and the registry's 7.8.5 is the
   same major but outside the range: current, not moved *)
fn test_npm_package_at_the_end_of_its_range_is_current (): bool =
  _npm_case("tests/npm/semver-current", "build/repin-tests/npm-current.upd", _now(),
    "npm\tsemver\t7.5.4\t7.5.4\t1204\tcurrent\n", "")

(* uuid 8.3.1 with >=8.0.0: the range allows 14.0.3, whose major step is not taken, and the
   newest 8.x is moved to *)
fn test_npm_range_that_allows_a_higher_major_does_not_take_it (): bool =
  _npm_case("tests/npm/uuid-open", "build/repin-tests/npm-open.upd", _now(),
    "npm\tuuid\t8.3.1\t8.3.2\t2145\tmoved\nnpm\tuuid\t8.3.1\t14.0.3\t13\tmajor, not moved\n",
    "uuid@8.3.2\n")

(* The records of the fixtures are the table of #410 byte for byte, one row of each status *)
fn test_npm_records_are_the_table_moved_and_major (): bool =
  _npm_table_is("tests/npm/typescript", _now(),
    "| Kind | Name | Old | New | Release age | Status |\n\
| --- | --- | --- | --- | --- | --- |\n\
| npm | typescript | 6.0.2 | 6.0.3 | 190 days | moved |\n\
| npm | typescript | 6.0.2 | 7.0.2 | 107 days | major, not moved |\n")

fn test_npm_records_are_the_table_too_new (): bool =
  _npm_table_is("tests/npm/psl-last", 1733134564L + 6L * 86400L,
    "| Kind | Name | Old | New | Release age | Status |\n\
| --- | --- | --- | --- | --- | --- |\n\
| npm | psl | 1.14.0 | 1.15.0 | 6 days | too new |\n")

fn test_npm_records_are_the_table_current (): bool =
  _npm_table_is("tests/npm/semver-current", _now(),
    "| Kind | Name | Old | New | Release age | Status |\n\
| --- | --- | --- | --- | --- | --- |\n\
| npm | semver | 7.5.4 | 7.5.4 | 1204 days | current |\n")

(* Two dependencies, one of a scoped name: rows and update lines in the order of the
   outdated text; a dependency with a candidate and a younger release moves to the
   candidate, and one with only a major has only the major row *)
fn test_npm_two_dependencies_in_order (): bool = let
  val () = _plant_npm(
    "{\"@scope/pkg\":{\"current\":\"1.0.0\",\"latest\":\"1.2.0\",\"wanted\":\"1.0.0\"},\
\"other\":{\"current\":\"2.0.0\",\"latest\":\"3.0.0\",\"wanted\":\"2.0.0\"}}",
    "{\"@scope/pkg\":{\"current\":\"1.0.0\",\"latest\":\"1.2.0\",\"wanted\":\"1.0.0\"}}",
    "@scope/pkg 1.0.0 1600000000\n@scope/pkg 1.1.0 1690000000\n@scope/pkg 1.2.0 1699900000\n\
other 2.0.0 1600000000\nother 3.0.0 1650000000\n")
in _npm_case("build/repin-tests/npm-planted", "build/repin-tests/npm-two.upd", 1700000000L,
    "npm\t@scope/pkg\t1.0.0\t1.1.0\t115\tmoved\nnpm\tother\t2.0.0\t3.0.0\t578\tmajor, not moved\n",
    "@scope/pkg@1.1.0\n") end

(* wanted newer than current, and no compatible entry, is the ceiling *)
fn test_npm_wanted_is_the_ceiling_without_a_compatible_entry (): bool = let
  val () = _plant_npm(
    "{\"a\":{\"current\":\"1.0.0\",\"latest\":\"1.3.0\",\"wanted\":\"1.1.0\"}}", "{}",
    "a 1.0.0 1600000000\na 1.1.0 1610000000\na 1.2.0 1620000000\na 1.3.0 1630000000\n")
in _npm_case("build/repin-tests/npm-planted", "build/repin-tests/npm-wanted.upd", 1700000000L,
    "npm\ta\t1.0.0\t1.1.0\t1041\tmoved\n", "a@1.1.0\n") end

(* nothing outdated: no rows, an empty list *)
fn test_npm_nothing_outdated_is_empty (): bool = let
  val () = _plant_npm("{}", "{}", "a 1.0.0 1600000000\n")
in _npm_case("build/repin-tests/npm-planted", "build/repin-tests/npm-empty.upd", 1700000000L,
    "", "") end

(* a version a row names that has no time is an error, and nothing is written *)
fn test_npm_row_version_without_a_time_fails_and_writes_nothing (): bool = let
  val () = _plant_npm(
    "{\"a\":{\"current\":\"1.0.0\",\"latest\":\"2.0.0\",\"wanted\":\"1.0.0\"}}", "{}",
    "a 1.0.0 1600000000\n")
in _npm_fails("build/repin-tests/npm-planted", 1700000000L) end

fn test_npm_current_version_without_a_time_fails (): bool = let
  val () = _plant_npm(
    "{\"a\":{\"current\":\"1.0.0\",\"latest\":\"1.0.0\",\"wanted\":\"1.0.0\"}}", "{}",
    "b 1.0.0 1600000000\n")
in _npm_fails("build/repin-tests/npm-planted", 1700000000L) end

(* a version that is not a plain tag in the facts fails *)
fn test_npm_prerelease_current_fails (): bool = let
  val () = _plant_npm(
    "{\"a\":{\"current\":\"1.0.0-rc1\",\"latest\":\"2.0.0\",\"wanted\":\"1.0.0-rc1\"}}",
    "{}", "a 1.0.0-rc1 1600000000\na 2.0.0 1610000000\n")
in _npm_fails("build/repin-tests/npm-planted", 1700000000L) end

(* an outdated text that is not JSON, not an object, or has an object that is not one fails *)
fn test_npm_outdated_that_is_not_json_fails (): bool = let
  val () = _plant_npm("{\"a\":", "{}", "a 1.0.0 1600000000\n")
in _npm_fails("build/repin-tests/npm-planted", 1700000000L) end

fn test_npm_outdated_with_trailing_text_fails (): bool = let
  val () = _plant_npm("{} x", "{}", "a 1.0.0 1600000000\n")
in _npm_fails("build/repin-tests/npm-planted", 1700000000L) end

fn test_npm_outdated_array_fails (): bool = let
  val () = _plant_npm("[]", "{}", "a 1.0.0 1600000000\n")
in _npm_fails("build/repin-tests/npm-planted", 1700000000L) end

fn test_npm_compatible_array_fails (): bool = let
  val () = _plant_npm("{}", "[]", "a 1.0.0 1600000000\n")
in _npm_fails("build/repin-tests/npm-planted", 1700000000L) end

fn test_npm_dependency_that_is_not_an_object_fails (): bool = let
  val () = _plant_npm("{\"a\":\"1.0.0\"}", "{}", "a 1.0.0 1600000000\n")
in _npm_fails("build/repin-tests/npm-planted", 1700000000L) end

fn test_npm_empty_outdated_fails (): bool = let
  val () = _plant_npm("", "{}", "a 1.0.0 1600000000\n")
in _npm_fails("build/repin-tests/npm-planted", 1700000000L) end

(* a line of the times that is not a times line is named by its number and fails *)
fn test_npm_bad_times_line_fails (): bool = let
  val () = _plant_npm("{}", "{}", "a 1.0.0 1600000000\na 1.1.0\n")
in _npm_fails("build/repin-tests/npm-planted", 1700000000L) end

fn test_npm_times_line_number_is_named (): bool =
  _bad_times_line("a 1.0.0 1600000000\nb 2.0.0 1700000000") = 0
  && _bad_times_line("a 1.0.0 1600000000\na 1.1.0\n") = 2
  && _bad_times_line("a 1.0.0 16000000000000\n") = 1
  && _bad_times_line("a 1.0.0 1600000000 x\n") = 1
  && _bad_times_line("a  1.0.0 1600000000\n") = 1
  && _bad_times_line(" a 1.0.0 1600000000\n") = 1
  && _bad_times_line("a 1.0.0 1600000000\n\nb 1.0.0 1\n") = 2
  && _bad_times_line("a 1.0.0 abc\n") = 1

(* a missing outdated file fails *)
fn test_npm_missing_file_fails (): bool = _npm_fails("build/repin-tests/npm-nowhere", 1700000000L)



(* ============================================================
   The Gradle wrapper
   ============================================================ *)

(* `repin gradle` over the files gradle-wrapper.properties and checksum.sha256 of the
   directory dir and the versions file, with the update lines written to the file updates,
   at now: its status and its records *)
fn _run_gradle {dir_len,versions_len,updates_len:nat | dir_len < 100; versions_len < 100;
  updates_len < 100}
  (dir: string dir_len, versions: string versions_len, updates: string updates_len, now: lint)
  : @(int, $B.sized_rope) = let
  var arguments : $B.builder(0) = $B.create()
  val () = $B.bput(arguments, dir)
  val () = $B.bput(arguments, "/gradle-wrapper.properties")
  val properties_stop = $B.length(arguments)
  val () = $B.bput(arguments, versions)
  val versions_stop = $B.length(arguments)
  val () = $B.bput(arguments, dir)
  val () = $B.bput(arguments, "/checksum.sha256")
  val checksum_stop = $B.length(arguments)
  val () = $B.bput(arguments, updates)
  val updates_stop = $B.length(arguments)
  val @(arguments_array, arguments_used) = $B.to_arr(arguments)
  val @(arguments_frozen, arguments_view) = $A.freeze<byte>(arguments_array)
  val records = $B.sized_rope_create()
  val status = run_gradle(arguments_view, 0, properties_stop, properties_stop, versions_stop,
    versions_stop, checksum_stop, checksum_stop, updates_stop, now, records)
  val () = $A.drop<byte>(arguments_frozen, arguments_view)
  val () = $A.free<byte>($A.thaw<byte>(arguments_frozen))
in @(status, records) end

(* The directory of files and the versions file, at now: the status is 0, and the records and
   the update lines are the literals *)
fn _gradle_case_with {dir_len,versions_len,updates_len,records_len,list_len:nat | dir_len < 100;
  versions_len < 100; updates_len < 100; list_len < 4096}
  (dir: string dir_len, versions: string versions_len, updates: string updates_len, now: lint,
   expected_records: string records_len, expected_list: string list_len): bool = let
  val () = _mkdir("build/repin-tests")
  val @(status, records) = _run_gradle(dir, versions, updates, now)
  val same = _rope_is(records, expected_records)
in status = 0 && same && _file_is(updates, expected_list) end

(* A directory of fixtures (tests/gradle, see its README) against the real versions text *)
fn _gradle_case {dir_len,updates_len,records_len,list_len:nat | dir_len < 100; updates_len < 100;
  list_len < 4096}
  (dir: string dir_len, updates: string updates_len, now: lint,
   expected_records: string records_len, expected_list: string list_len): bool =
  _gradle_case_with(dir, "tests/gradle/versions.json", updates, now, expected_records,
    expected_list)

(* The planted directory and its versions file *)
fn _planted_case {updates_len,records_len,list_len:nat | updates_len < 100; list_len < 4096}
  (updates: string updates_len, now: lint, expected_records: string records_len,
   expected_list: string list_len): bool =
  _gradle_case_with("build/repin-tests/gradle-planted",
    "build/repin-tests/gradle-planted/versions.json", updates, now, expected_records,
    expected_list)

(* The records of a fixture directory, as a table (#410) *)
fn _gradle_table_is {dir_len,table_len:nat | dir_len < 100; table_len < 4096}
  (dir: string dir_len, now: lint, table: string table_len): bool = let
  val () = _mkdir("build/repin-tests")
  val @(status, records) = _run_gradle(dir, "tests/gradle/versions.json",
    "build/repin-tests/gradle-table.upd", now)
  val same = _records_table_is(records, table)
in status = 0 && same end

(* The three files of the planted directory: the properties, the versions and the checksum *)
fn _plant_gradle {properties_len,versions_len,checksum_len:nat | properties_len < 4096;
  versions_len < 4096; checksum_len < 4096}
  (properties: string properties_len, versions: string versions_len,
   checksum: string checksum_len): void = let
  val () = _mkdir("build/repin-tests")
  val () = _mkdir("build/repin-tests/gradle-planted")
  val () = _make_file("build/repin-tests/gradle-planted/gradle-wrapper.properties", properties, 420)
  val () = _make_file("build/repin-tests/gradle-planted/versions.json", versions, 420)
  val () = _make_file("build/repin-tests/gradle-planted/checksum.sha256", checksum, 420)
in () end

(* The planted directory fails (status 1) and the update file, which holds "kept", is as it
   was *)
fn _planted_fails (now: lint): bool = let
  val () = _mkdir("build/repin-tests")
  val () = _make_file("build/repin-tests/gradle-kept.upd", "kept\n", 420)
  val @(status, records) = _run_gradle("build/repin-tests/gradle-planted",
    "build/repin-tests/gradle-planted/versions.json", "build/repin-tests/gradle-kept.upd", now)
  val () = discard_rope(records)
in status = 1 && _file_is("build/repin-tests/gradle-kept.upd", "kept\n") end

(* The number of the first refused line of the properties text, and whether the version of
   its distributionUrl line is the literal (the empty one when there is none) *)
fn _properties_line {properties_len:nat | properties_len < 4096}
  (properties: string properties_len): int = let
  val @(array, used) = _text_array(properties)
  val @(frozen, view) = $A.freeze<byte>(array)
  val @(bad, _, _) = scan_properties(view, used)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in bad end

fn _properties_version_is {properties_len,version_len:nat | properties_len < 4096; version_len < 4096}
  (properties: string properties_len, version: string version_len): bool = let
  val @(array, used) = _text_array(properties)
  val @(frozen, view) = $A.freeze<byte>(array)
  val @(version_array, version_used) = _text_array(version)
  val @(version_frozen, version_view) = $A.freeze<byte>(version_array)
  val @(bad, start, stop) = scan_properties(view, used)
  val same = spans_equal(view, start, stop, version_view, 0, version_used)
  val () = $A.drop<byte>(version_frozen, version_view)
  val () = $A.free<byte>($A.thaw<byte>(version_frozen))
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in bad = 0 && same end

(* Whether the build time text is not a build time, or is the seconds *)
fn _seconds_of {text_len:nat | text_len < 4096} (text: string text_len, ok: bool, seconds: lint): bool = let
  val @(array, used) = _text_array(text)
  val @(frozen, view) = $A.freeze<byte>(array)
  val @(parsed, value) = build_seconds(view, 0, used)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in if ok then parsed && value = seconds else ~parsed end

(* --- the real versions text (tests/gradle/versions.json, read on 2026-10-24) --- *)

(* an old wrapper moves to the newest stable release of its major with the published
   checksum of that release; the newest of the higher major is its own row *)
fn test_gradle_old_wrapper_moves_to_the_newest_stable_of_its_major (): bool =
  _gradle_case("tests/gradle/old-wrapper", "build/repin-tests/gradle-old.upd", 1792843200L,
    "gradle\tgradle\t8.5\t8.14.6\t16\tmoved\ngradle\tgradle\t8.5\t9.8.2\t4\tmajor, not moved\n",
    "8.14.6\n7988ed071b2a07900e2ec715fca15c6ab72bce6db433af301fa7fa7e9407bd24\n")

(* a snapshot and a nightly newer than the newest stable release are ignored *)
fn test_gradle_snapshot_and_nightly_newer_than_the_stable_are_ignored (): bool =
  _gradle_case("tests/gradle/snapshot-newer", "build/repin-tests/gradle-snapshot.upd",
    1794312000L, "gradle\tgradle\t9.4.0\t9.8.2\t21\tmoved\n",
    "9.8.2\n21bd5da2de49b642904077f38c0efdc7778e92b3ed0889392dca61b97e389607\n")

(* release candidates (9.8.0-rc-1 to 3, 8 days old) newer than the newest stable are ignored *)
fn test_gradle_release_candidate_newer_than_the_stable_is_ignored (): bool =
  _gradle_case("tests/gradle/release-candidate-newer", "build/repin-tests/gradle-rc.upd",
    1790771095L, "gradle\tgradle\t9.6.0\t9.7.1\t41\tmoved\n",
    "9.7.1\nacd53f1edaf02f1a8ff99879f8a34b302661a057d9b063ae9e35b552f804d20a\n")

(* 9.8.0 is 6 days old: the release before it is the target *)
fn test_gradle_stable_six_days_old_is_skipped_for_the_one_before (): bool =
  _gradle_case("tests/gradle/six-days-old", "build/repin-tests/gradle-six.upd",
    1790257200L + 6L * 86400L, "gradle\tgradle\t9.6.0\t9.7.1\t41\tmoved\n",
    "9.7.1\nacd53f1edaf02f1a8ff99879f8a34b302661a057d9b063ae9e35b552f804d20a\n")

(* 9.8.0 one second short of 7 days: still skipped *)
fn test_gradle_stable_one_second_short_of_seven_days_is_skipped (): bool =
  _gradle_case("tests/gradle/six-days-old", "build/repin-tests/gradle-short.upd",
    1790257200L + 604799L, "gradle\tgradle\t9.6.0\t9.7.1\t42\tmoved\n",
    "9.7.1\nacd53f1edaf02f1a8ff99879f8a34b302661a057d9b063ae9e35b552f804d20a\n")

(* 9.8.0 exactly 7 days old: moved to it *)
fn test_gradle_stable_exactly_seven_days_old_is_moved (): bool =
  _gradle_case("tests/gradle/seven-days-old", "build/repin-tests/gradle-seven.upd",
    1790257200L + 604800L, "gradle\tgradle\t9.6.0\t9.8.0\t7\tmoved\n",
    "9.8.0\nbafd5ce9cfaea0fbccfdc8439a1ac42fbd4cd9c89dc9a988228d8a2639a58e6c\n")

(* the newest of its major, and a newer major: that is the only row, nothing is written *)
fn test_gradle_newer_major_is_not_moved (): bool =
  _gradle_case("tests/gradle/major-not-moved", "build/repin-tests/gradle-major.upd", 1792843200L,
    "gradle\tgradle\t8.14.6\t9.8.2\t4\tmajor, not moved\n", "")

(* a wrapper at the newest stable release is current *)
fn test_gradle_wrapper_at_the_target_is_current (): bool =
  _gradle_case("tests/gradle/current", "build/repin-tests/gradle-current.upd", 1792843200L,
    "gradle\tgradle\t9.8.2\t9.8.2\t4\tcurrent\n", "")

(* the only newer release is 4 days old: too new *)
fn test_gradle_only_newer_release_under_seven_days_is_too_new (): bool =
  _gradle_case("tests/gradle/too-new", "build/repin-tests/gradle-young.upd", 1792843200L,
    "gradle\tgradle\t9.8.1\t9.8.2\t4\ttoo new\n", "")

(* the records are the table of #410, byte for byte *)
fn test_gradle_records_are_the_table_moved_and_major (): bool =
  _gradle_table_is("tests/gradle/old-wrapper", 1792843200L,
"| Kind | Name | Old | New | Release age | Status |\n\
| --- | --- | --- | --- | --- | --- |\n\
| gradle | gradle | 8.5 | 8.14.6 | 16 days | moved |\n\
| gradle | gradle | 8.5 | 9.8.2 | 4 days | major, not moved |\n")

fn test_gradle_records_are_the_table_major_only (): bool =
  _gradle_table_is("tests/gradle/major-not-moved", 1792843200L,
"| Kind | Name | Old | New | Release age | Status |\n\
| --- | --- | --- | --- | --- | --- |\n\
| gradle | gradle | 8.14.6 | 9.8.2 | 4 days | major, not moved |\n")

fn test_gradle_records_are_the_table_current (): bool =
  _gradle_table_is("tests/gradle/current", 1792843200L,
"| Kind | Name | Old | New | Release age | Status |\n\
| --- | --- | --- | --- | --- | --- |\n\
| gradle | gradle | 9.8.2 | 9.8.2 | 4 days | current |\n")

fn test_gradle_records_are_the_table_too_new (): bool =
  _gradle_table_is("tests/gradle/too-new", 1792843200L,
"| Kind | Name | Old | New | Release age | Status |\n\
| --- | --- | --- | --- | --- | --- |\n\
| gradle | gradle | 9.8.1 | 9.8.2 | 4 days | too new |\n")

(* the build times of the real body, with their zone offsets, are the seconds of UTC *)
fn test_gradle_build_time_is_utc_seconds (): bool =
  _seconds_of("20250704131544+0000", true, 1751634944L)
  && _seconds_of("20120313171009+0100", true, 1331655009L)
  && _seconds_of("20110227141320+1100", true, 1298776400L)
  && _seconds_of("20260101000000-0100", true, 1767229200L)
  && _seconds_of("19700101000000+0000", true, 0L)
  && _seconds_of("20000229235959+0000", true, 951868799L)

fn test_gradle_build_time_that_is_not_one_is_refused (): bool =
  _seconds_of("20250704131544", false, 0L)
  && _seconds_of("20250704131544+000", false, 0L)
  && _seconds_of("20250704131544+00000", false, 0L)
  && _seconds_of("20250704131544 0000", false, 0L)
  && _seconds_of("2025070413154x+0000", false, 0L)
  && _seconds_of("20251304131544+0000", false, 0L)
  && _seconds_of("20250004131544+0000", false, 0L)
  && _seconds_of("20250732131544+0000", false, 0L)
  && _seconds_of("20250704241544+0000", false, 0L)
  && _seconds_of("20250704136044+0000", false, 0L)
  && _seconds_of("20250704131560+0000", false, 0L)
  && _seconds_of("20250704131544+2400", false, 0L)
  && _seconds_of("20250704131544+0060", false, 0L)
  && _seconds_of("19691231235959+0000", false, 0L)
  && _seconds_of("19700101000000+0100", false, 0L)


(* a snapshot that has a plain version is no target *)
fn test_gradle_snapshot_flag_makes_a_release_no_target (): bool = let
  val () = _plant_gradle("distributionUrl=https\\://services.gradle.org/distributions/gradle-9.8.0-bin.zip\n",
    "[{\"version\":\"9.8.1\",\"buildTime\":\"20260101000000+0000\",\"snapshot\":true,\"nightly\":false,\"rcFor\":\"\"},{\"version\":\"9.8.0\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"}]",
    "")
in _planted_case("build/repin-tests/gradle-snapshot_flag_makes_a_release_no_target.upd", 1800000000L,
    "gradle\tgradle\t9.8.0\t9.8.0\t744\tcurrent\n", "") end

(* a nightly that has a plain version is no target *)
fn test_gradle_nightly_flag_makes_a_release_no_target (): bool = let
  val () = _plant_gradle("distributionUrl=https\\://services.gradle.org/distributions/gradle-9.8.0-bin.zip\n",
    "[{\"version\":\"9.8.1\",\"buildTime\":\"20260101000000+0000\",\"snapshot\":false,\"nightly\":true,\"rcFor\":\"\"},{\"version\":\"9.8.0\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"}]",
    "")
in _planted_case("build/repin-tests/gradle-nightly_flag_makes_a_release_no_target.upd", 1800000000L,
    "gradle\tgradle\t9.8.0\t9.8.0\t744\tcurrent\n", "") end

(* a release candidate that has a plain version is no target *)
fn test_gradle_rcfor_makes_a_release_no_target (): bool = let
  val () = _plant_gradle("distributionUrl=https\\://services.gradle.org/distributions/gradle-9.8.0-bin.zip\n",
    "[{\"version\":\"9.8.1\",\"buildTime\":\"20260101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"9.8.1\"},{\"version\":\"9.8.0\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"}]",
    "")
in _planted_case("build/repin-tests/gradle-rcfor_makes_a_release_no_target.upd", 1800000000L,
    "gradle\tgradle\t9.8.0\t9.8.0\t744\tcurrent\n", "") end

(* a version that is no plain version tag is no target *)
fn test_gradle_version_that_is_not_plain_is_no_target (): bool = let
  val () = _plant_gradle("distributionUrl=https\\://services.gradle.org/distributions/gradle-9.8.0-bin.zip\n",
    "[{\"version\":\"9.8.1-milestone-1\",\"buildTime\":\"20260101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"},{\"version\":\"9.8.0\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"}]",
    "")
in _planted_case("build/repin-tests/gradle-version_that_is_not_plain_is_no_target.upd", 1800000000L,
    "gradle\tgradle\t9.8.0\t9.8.0\t744\tcurrent\n", "") end

(* a release that is not stable needs no build time *)
fn test_gradle_non_stable_release_needs_no_build_time (): bool = let
  val () = _plant_gradle("distributionUrl=https\\://services.gradle.org/distributions/gradle-9.8.0-bin.zip\n",
    "[{\"version\":\"9.8.1\",\"buildTime\":\"x\",\"snapshot\":true,\"nightly\":false,\"rcFor\":\"\"},{\"version\":\"9.8.0\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"}]",
    "")
in _planted_case("build/repin-tests/gradle-non_stable_release_needs_no_build_time.upd", 1800000000L,
    "gradle\tgradle\t9.8.0\t9.8.0\t744\tcurrent\n", "") end

(* a zone offset is applied: 9.8.1 was built at 2026-12-30 23:00 UTC (the text says 2026-12-31
   00:00 at +0100), so it is exactly 7 days old at the second of the case *)
fn test_gradle_zone_offset_is_applied_to_the_age (): bool = let
  val () = _plant_gradle("distributionUrl=https\\://services.gradle.org/distributions/gradle-9.8.0-bin.zip\n",
    "[{\"version\":\"9.8.1\",\"buildTime\":\"20261231000000+0100\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"},{\"version\":\"9.8.0\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"}]",
    "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef")
in _planted_case("build/repin-tests/gradle-zone.upd", 1799276400L,
    "gradle\tgradle\t9.8.0\t9.8.1\t7\tmoved\n", "9.8.1\n0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\n") end

fn test_gradle_zone_offset_one_second_short_is_too_new (): bool = let
  val () = _plant_gradle("distributionUrl=https\\://services.gradle.org/distributions/gradle-9.8.0-bin.zip\n",
    "[{\"version\":\"9.8.1\",\"buildTime\":\"20261231000000+0100\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"},{\"version\":\"9.8.0\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"}]",
    "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef")
in _planted_case("build/repin-tests/gradle-zone2.upd", 1799276399L,
    "gradle\tgradle\t9.8.0\t9.8.1\t6\ttoo new\n", "") end

(* the published checksum may end in one newline; the update lines hold it once *)
fn test_gradle_checksum_with_a_newline_is_copied_without_it (): bool = let
  val () = _plant_gradle("distributionUrl=https\\://services.gradle.org/distributions/gradle-9.8.0-bin.zip\n",
    "[{\"version\":\"9.8.1\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"},{\"version\":\"9.8.0\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"}]",
    "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\n")
in _planted_case("build/repin-tests/gradle-checksum_with_a_newline_is_copied_without_it.upd", 1800000000L,
    "gradle\tgradle\t9.8.0\t9.8.1\t744\tmoved\n", "9.8.1\n0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\n") end

(* the published checksum as it is *)
fn test_gradle_checksum_without_a_newline_is_copied (): bool = let
  val () = _plant_gradle("distributionUrl=https\\://services.gradle.org/distributions/gradle-9.8.0-bin.zip\n",
    "[{\"version\":\"9.8.1\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"},{\"version\":\"9.8.0\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"}]",
    "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef")
in _planted_case("build/repin-tests/gradle-checksum_without_a_newline_is_copied.upd", 1800000000L,
    "gradle\tgradle\t9.8.0\t9.8.1\t744\tmoved\n", "9.8.1\n0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\n") end

(* a move with no checksum fails and writes nothing *)
fn test_gradle_empty_checksum_of_a_move_fails (): bool = let
  val () = _plant_gradle("distributionUrl=https\\://services.gradle.org/distributions/gradle-9.8.0-bin.zip\n",
    "[{\"version\":\"9.8.1\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"},{\"version\":\"9.8.0\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"}]",
    "")
in _planted_fails(1800000000L) end

(* a checksum of 63 digits fails *)
fn test_gradle_short_checksum_of_a_move_fails (): bool = let
  val () = _plant_gradle("distributionUrl=https\\://services.gradle.org/distributions/gradle-9.8.0-bin.zip\n",
    "[{\"version\":\"9.8.1\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"},{\"version\":\"9.8.0\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"}]",
    "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcde")
in _planted_fails(1800000000L) end

(* a checksum in upper case fails *)
fn test_gradle_upper_case_checksum_of_a_move_fails (): bool = let
  val () = _plant_gradle("distributionUrl=https\\://services.gradle.org/distributions/gradle-9.8.0-bin.zip\n",
    "[{\"version\":\"9.8.1\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"},{\"version\":\"9.8.0\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"}]",
    "0123456789ABCDEF0123456789ABCDEF0123456789ABCDEF0123456789ABCDEF")
in _planted_fails(1800000000L) end

(* a checksum with two newlines fails *)
fn test_gradle_checksum_with_two_newlines_fails (): bool = let
  val () = _plant_gradle("distributionUrl=https\\://services.gradle.org/distributions/gradle-9.8.0-bin.zip\n",
    "[{\"version\":\"9.8.1\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"},{\"version\":\"9.8.0\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"}]",
    "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\n\n")
in _planted_fails(1800000000L) end

(* a checksum with a blank after it fails *)
fn test_gradle_checksum_with_a_blank_fails (): bool = let
  val () = _plant_gradle("distributionUrl=https\\://services.gradle.org/distributions/gradle-9.8.0-bin.zip\n",
    "[{\"version\":\"9.8.1\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"},{\"version\":\"9.8.0\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"}]",
    "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef ")
in _planted_fails(1800000000L) end

(* a wrapper whose version is no stable release of the versions fails *)
fn test_gradle_wrapper_version_that_is_no_stable_release_fails (): bool = let
  val () = _plant_gradle("distributionUrl=https\\://services.gradle.org/distributions/gradle-9.9.9-bin.zip\n",
    "[{\"version\":\"9.8.0\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"}]", "")
in _planted_fails(1800000000L) end

(* a stable release with a build time that is none fails *)
fn test_gradle_stable_release_with_a_bad_build_time_fails (): bool = let
  val () = _plant_gradle("distributionUrl=https\\://services.gradle.org/distributions/gradle-9.8.0-bin.zip\n",
    "[{\"version\":\"9.8.1\",\"buildTime\":\"x\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"},{\"version\":\"9.8.0\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"}]", "")
in _planted_fails(1800000000L) end

(* a release with no snapshot flag fails *)
fn test_gradle_release_without_snapshot_fails (): bool = let
  val () = _plant_gradle("distributionUrl=https\\://services.gradle.org/distributions/gradle-9.8.0-bin.zip\n",
    "[{\"version\":\"9.8.1\",\"buildTime\":\"20250101000000+0000\",\"nightly\":false,\"rcFor\":\"\"},{\"version\":\"9.8.0\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"}]", "")
in _planted_fails(1800000000L) end

(* a release with no rcFor fails *)
fn test_gradle_release_without_rcfor_fails (): bool = let
  val () = _plant_gradle("distributionUrl=https\\://services.gradle.org/distributions/gradle-9.8.0-bin.zip\n",
    "[{\"version\":\"9.8.1\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false},{\"version\":\"9.8.0\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"}]", "")
in _planted_fails(1800000000L) end

(* a release with no version fails *)
fn test_gradle_release_without_version_fails (): bool = let
  val () = _plant_gradle("distributionUrl=https\\://services.gradle.org/distributions/gradle-9.8.0-bin.zip\n",
    "[{\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"},{\"version\":\"9.8.0\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"}]", "")
in _planted_fails(1800000000L) end

(* a versions text that is an object fails *)
fn test_gradle_versions_that_are_an_object_fail (): bool = let
  val () = _plant_gradle("distributionUrl=https\\://services.gradle.org/distributions/gradle-9.8.0-bin.zip\n",
    "{}", "")
in _planted_fails(1800000000L) end

(* a versions text that is not JSON fails *)
fn test_gradle_versions_that_are_no_json_fail (): bool = let
  val () = _plant_gradle("distributionUrl=https\\://services.gradle.org/distributions/gradle-9.8.0-bin.zip\n",
    "[{", "")
in _planted_fails(1800000000L) end

(* a versions text with text after the array fails *)
fn test_gradle_versions_with_trailing_text_fail (): bool = let
  val () = _plant_gradle("distributionUrl=https\\://services.gradle.org/distributions/gradle-9.8.0-bin.zip\n",
    "[{\"version\":\"9.8.0\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"}] x", "")
in _planted_fails(1800000000L) end

(* an empty versions text fails *)
fn test_gradle_empty_versions_fail (): bool = let
  val () = _plant_gradle("distributionUrl=https\\://services.gradle.org/distributions/gradle-9.8.0-bin.zip\n",
    "", "")
in _planted_fails(1800000000L) end

(* a release that is not an object fails *)
fn test_gradle_release_that_is_no_object_fails (): bool = let
  val () = _plant_gradle("distributionUrl=https\\://services.gradle.org/distributions/gradle-9.8.0-bin.zip\n",
    "[1,{\"version\":\"9.8.0\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"}]", "")
in _planted_fails(1800000000L) end

(* a properties text with no distributionUrl line fails *)
fn test_gradle_properties_with_no_distribution_url_fail (): bool = let
  val () = _plant_gradle("distributionBase=GRADLE_USER_HOME\n",
    "[{\"version\":\"9.8.0\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"}]", "")
in _planted_fails(1800000000L) end

(* a distributionUrl of the -all.zip distribution is refused *)
fn test_gradle_properties_with_the_all_distribution_fail (): bool = let
  val () = _plant_gradle("distributionUrl=https\\://services.gradle.org/distributions/gradle-9.8.0-all.zip\n",
    "[{\"version\":\"9.8.0\",\"buildTime\":\"20250101000000+0000\",\"snapshot\":false,\"nightly\":false,\"rcFor\":\"\"}]", "")
in _planted_fails(1800000000L) end

(* a missing properties file fails *)
fn test_gradle_missing_file_fails (): bool = let
  val () = _mkdir("build/repin-tests")
  val () = _make_file("build/repin-tests/gradle-kept.upd", "kept\n", 420)
  val @(status, records) = _run_gradle("build/repin-tests/gradle-nowhere",
    "tests/gradle/versions.json", "build/repin-tests/gradle-kept.upd", 1800000000L)
  val () = discard_rope(records)
in status = 1 && _file_is("build/repin-tests/gradle-kept.upd", "kept\n") end

(* the first refused line of a properties text is named by its number *)
fn test_gradle_refused_lines_are_named_by_their_number (): bool =
  true
  && _properties_line("a=1\ndistributionUrl=https\\://services.gradle.org/distributions/gradle-8.5-all.zip\n") = 2
  && _properties_line("distributionUrl=https://services.gradle.org/distributions/gradle-8.5-bin.zip\n") = 1
  && _properties_line("distributionUrl=https\\://example.com/distributions/gradle-8.5-bin.zip\n") = 1
  && _properties_line(" distributionUrl=https\\://services.gradle.org/distributions/gradle-8.5-bin.zip\n") = 1
  && _properties_line("distributionUrl = https\\://services.gradle.org/distributions/gradle-8.5-bin.zip\n") = 1
  && _properties_line("distributionUrl:https\\://services.gradle.org/distributions/gradle-8.5-bin.zip\n") = 1
  && _properties_line("distributionUrl=https\\://services.gradle.org/distributions/gradle-8.5-bin.zip\r\n") = 1
  && _properties_line("distributionUrl=https\\://services.gradle.org/distributions/gradle-8.5-rc-1-bin.zip\n") = 1
  && _properties_line("distributionUrl=https\\://services.gradle.org/distributions/gradle--bin.zip\n") = 1
  && _properties_line("distributionUrl=Https\\://services.gradle.org/distributions/gradle-8.5-bin.zip\n") = 1
  && _properties_line("distributionUrl=https\\://services.gradle.org/distributions/gradle-8.5-bin.zip\ndistributionUrl=https\\://services.gradle.org/distributions/gradle-8.5-bin.zip\n") = 2
  && _properties_line("distributionSha256Sum=0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\n") = 0
  && _properties_line("distributionSha256Sum=0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcde\n") = 1
  && _properties_line("distributionSha256Sum=0123456789ABCDEF0123456789ABCDEF0123456789ABCDEF0123456789ABCDEF\n") = 1
  && _properties_line("distributionSha256Sum=0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\ndistributionUrl=https\\://services.gradle.org/distributions/gradle-8.5-bin.zip\ndistributionSha256Sum=0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\n") = 3
  && _properties_line(" distributionSha256Sum=0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\n") = 1
  && _properties_line("distributionSha256Sum = 0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\n") = 1
  && _properties_line("distributionSha256Sum:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef\n") = 1
  && _properties_line("# distributionUrl=bogus\n!distributionUrl=bogus\ndistributionUrlX=bogus\ndistributionUrl=https\\://services.gradle.org/distributions/gradle-8.5-bin.zip\n") = 0
  && _properties_line("# a comment\n\n   \nnetworkTimeout=10000\n") = 0
  && _properties_line("") = 0

fn test_gradle_the_version_of_the_distribution_url_is_found (): bool =
  _properties_version_is("distributionUrl=https\\://services.gradle.org/distributions/gradle-8.5-bin.zip\n", "8.5")
  && _properties_version_is("a=1\ndistributionUrl=https\\://services.gradle.org/distributions/gradle-8.5-bin.zip", "8.5")
  && _properties_version_is("# distributionUrl=https\\://services.gradle.org/distributions/gradle-8.5-bin.zip\n", "")
  && _properties_version_is("", "")
  && _properties_version_is("distributionUrl=https\\://services.gradle.org/distributions/gradle-8.5-bin.zip\nb=2\n", "8.5")


(* ============================================================
   The repin path rule (#466)
   ============================================================ *)

fn test_path_rule_accepts_plain_paths (): bool =
  true
  && _path_passes("fixture")
  && _path_passes("tests/relock-pins/repin")
  && _path_passes("a/b.c@d+e=f,g-h_i")
  && _path_passes("fixture/pin.txt\nfixture/other.txt\n")
  && _path_passes("fixture\n\n\nother\n")
  && _path_passes(".gitignore")
  && _path_passes("a.git/b")
  && _path_passes("..a/b..")
  && _path_passes(".github2")
  && _path_passes(".gitmodulesx")

fn test_path_rule_refuses_no_path (): bool =
  true
  && _paths_are("", 1, "::error::repin-paths is empty: nothing would be committed\n")
  && _paths_are("\n\n", 1, "::error::repin-paths is empty: nothing would be committed\n")

fn test_path_rule_refuses_the_start_and_the_end (): bool =
  true
  && _paths_are("/etc", 1, "::error::repin-paths names a path that is refused: /etc\n")
  && _paths_are("-fixture", 1, "::error::repin-paths names a path that is refused: -fixture\n")
  && _paths_are("fixture/", 1, "::error::repin-paths names a path that is refused: fixture/\n")
  && _paths_are("/", 1, "::error::repin-paths names a path that is refused: /\n")

fn test_path_rule_refuses_an_empty_dot_or_dotdot_component (): bool =
  true
  && _paths_are("a//b", 1, "::error::repin-paths names a path that is refused: a//b\n")
  && _paths_are("./a", 1, "::error::repin-paths names a path that is refused: ./a\n")
  && _paths_are("a/./b", 1, "::error::repin-paths names a path that is refused: a/./b\n")
  && _paths_are("a/.", 1, "::error::repin-paths names a path that is refused: a/.\n")
  && _paths_are("..", 1, "::error::repin-paths names a path that is refused: ..\n")
  && _paths_are("../x", 1, "::error::repin-paths names a path that is refused: ../x\n")
  && _paths_are("a/../b", 1, "::error::repin-paths names a path that is refused: a/../b\n")
  && _paths_are("a/..", 1, "::error::repin-paths names a path that is refused: a/..\n")

fn test_path_rule_refuses_a_name_git_reads_at_any_depth_in_any_case (): bool =
  true
  && _paths_are(".git", 1, "::error::repin-paths names a path that is refused: .git\n")
  && _paths_are(".github", 1, "::error::repin-paths names a path that is refused: .github\n")
  && _paths_are(".gitmodules", 1, "::error::repin-paths names a path that is refused: .gitmodules\n")
  && _paths_are(".gitattributes", 1, "::error::repin-paths names a path that is refused: .gitattributes\n")
  && _paths_are("fixture/.GIT", 1, "::error::repin-paths names a path that is refused: fixture/.GIT\n")
  && _paths_are("a/.GitHub/b", 1, "::error::repin-paths names a path that is refused: a/.GitHub/b\n")
  && _paths_are("a/b/.GITMODULES", 1, "::error::repin-paths names a path that is refused: a/b/.GITMODULES\n")
  && _paths_are("x/.gitAttributes/y", 1, "::error::repin-paths names a path that is refused: x/.gitAttributes/y\n")

fn test_path_rule_refuses_a_character_outside_the_set (): bool =
  true
  && _paths_are("a b", 1, "::error::repin-paths names a path that is refused: a b\n")
  && _paths_are("a\tb", 1, "::error::repin-paths names a path that is refused: a\tb\n")
  && _paths_are("a\\b", 1, "::error::repin-paths names a path that is refused: a\\b\n")
  && _paths_are("a:b", 1, "::error::repin-paths names a path that is refused: a:b\n")
  && _paths_are("a*", 1, "::error::repin-paths names a path that is refused: a*\n")
  && _paths_are("a\r", 1, "::error::repin-paths names a path that is refused: a\r\n")
  && _paths_are(" ", 1, "::error::repin-paths names a path that is refused:  \n")

fn test_path_rule_names_the_first_refused_path_after_good_ones (): bool =
  _paths_are("fixture\nother\n../x\n/etc\n", 1,
    "::error::repin-paths names a path that is refused: ../x\n")

(* ============================================================
   The members of a tar (#466)
   ============================================================ *)

fn test_members_of_a_whole_tar_pass (): bool =
  true
  && _members_are(
       "drwxr-xr-x 0/0               0 2026-10-25 23:32 fx/\n-rw-r--r-- 0/0               2 2026-10-25 23:32 fx/sub/o.txt\n-rw-r--r-- 0/0               2 2026-10-25 23:32 fx/pin.txt\n",
       "fx\n", "100", 0, "")
  && _members_are("-rwxr-xr-x 0/0 4 2026-10-25 23:32 fx.txt\n", "fx.txt\n", "4", 0, "")
  && _members_are("drwxr-xr-x 0/0 0 2026-10-25 23:32 fx\n", "fx\n", "0", 0, "")

fn test_members_with_a_link_are_refused (): bool =
  _members_are(
    "drwxr-xr-x 0/0               0 2026-10-25 23:32 fx/\nlrwxrwxrwx 0/0               0 2026-10-25 23:32 fx/lnk -> /etc/passwd\n",
    "fx\n", "100", 1,
    "::error::a member that is not a regular file or a directory: lrwxrwxrwx 0/0               0 2026-10-25 23:32 fx/lnk -> /etc/passwd\n")

fn test_members_that_are_devices_are_refused (): bool =
  _members_are("crw-r--r-- 0/0 1,3 2026-10-25 23:32 fx/dev\n", "fx\n", "100", 1,
    "::error::a member that is not a regular file or a directory: crw-r--r-- 0/0 1,3 2026-10-25 23:32 fx/dev\n")
  && _members_are("brw-r--r-- 0/0 8,0 2026-10-25 23:32 fx/blk\n", "fx\n", "100", 1,
    "::error::a member that is not a regular file or a directory: brw-r--r-- 0/0 8,0 2026-10-25 23:32 fx/blk\n")

fn test_members_that_are_pipes_are_refused (): bool =
  _members_are("prw-r--r-- 0/0 0 2026-10-25 23:32 fx/pipe\n", "fx\n", "100", 1,
    "::error::a member that is not a regular file or a directory: prw-r--r-- 0/0 0 2026-10-25 23:32 fx/pipe\n")

fn test_members_that_are_hard_links_are_refused (): bool =
  _members_are("hrw-r--r-- 0/0 0 2026-10-25 23:32 fx/h link to fx/a\n", "fx\n", "100", 1,
    "::error::a member that is not a regular file or a directory: hrw-r--r-- 0/0 0 2026-10-25 23:32 fx/h link to fx/a\n")

fn test_members_outside_the_listed_paths_are_refused (): bool =
  true
  && _members_are("-rw-r--r-- 0/0 2 2026-10-25 23:32 outside.txt\n", "fx\n", "100", 1,
       "::error::a member outside the listed paths or with a refused name: outside.txt\n")
  && _members_are("-rw-r--r-- 0/0 2 2026-10-25 23:32 fx-two/x\n", "fx\n", "100", 1,
       "::error::a member outside the listed paths or with a refused name: fx-two/x\n")
  && _members_are("-rw-r--r-- 0/0 2 2026-10-25 23:32 f\n", "fx\n", "100", 1,
       "::error::a member outside the listed paths or with a refused name: f\n")

fn test_members_with_a_name_the_rule_refuses_are_refused (): bool =
  true
  && _members_are("-rw-r--r-- 0/0 2 2026-10-25 23:32 fx/../x\n", "fx\n", "100", 1,
       "::error::a member outside the listed paths or with a refused name: fx/../x\n")
  && _members_are("-rw-r--r-- 0/0 2 2026-10-25 23:32 fx/.github/x\n", "fx\n", "100", 1,
       "::error::a member outside the listed paths or with a refused name: fx/.github/x\n")
  && _members_are("-rw-r--r-- 0/0 2 2026-10-25 23:32 /fx/x\n", "fx\n", "100", 1,
       "::error::a member outside the listed paths or with a refused name: /fx/x\n")
  && _members_are("-rw-r--r-- 0/0 2 2026-10-25 23:32 fx/a b\n", "fx\n", "100", 1,
       "::error::a member outside the listed paths or with a refused name: fx/a b\n")
  && _members_are("-rw-r--r-- 0/0 2 2026-10-25 23:32 fx/a\\nb\n", "fx\n", "100", 1,
       "::error::a member outside the listed paths or with a refused name: fx/a\\nb\n")

fn test_members_over_the_cap_are_refused (): bool =
  true
  && _members_are("-rw-r--r-- 0/0 2 2026-10-25 23:32 fx\n", "fx\n", "1", 1,
       "::error::the repinned files are over repin-max-bytes\n")
  && _members_are("-rw-r--r-- 0/0 2 2026-10-25 23:32 fx/a\n-rw-r--r-- 0/0 2 2026-10-25 23:32 fx/b\ndrwxr-xr-x 0/0 0 2026-10-25 23:32 fx/\n", "fx\n", "3", 1,
       "::error::the repinned files are over repin-max-bytes\n")
  && _members_are("-rw-r--r-- 0/0 2 2026-10-25 23:32 fx/a\n-rw-r--r-- 0/0 2 2026-10-25 23:32 fx/b\ndrwxr-xr-x 0/0 0 2026-10-25 23:32 fx/\n", "fx\n", "4", 0, "")

fn test_members_that_do_not_hold_a_listed_path_are_refused (): bool =
  true
  && _members_are("drwxr-xr-x 0/0 0 2026-10-25 23:32 fx/\n", "fx\ngone\n", "100", 1,
       "::error::the repinned files do not hold gone\n")
  && _members_are("-rw-r--r-- 0/0 2 2026-10-25 23:32 fx/a\n", "fx\n", "100", 1,
       "::error::the repinned files do not hold fx\n")
  && _members_are("", "fx\n", "100", 1, "::error::the repinned files do not hold fx\n")

fn test_members_check_the_paths_with_the_rule_first (): bool =
  true
  && _members_are("drwxr-xr-x 0/0 0 2026-10-25 23:32 fx/\n", "", "100", 1,
       "::error::repin-paths is empty: nothing would be committed\n")
  && _members_are("drwxr-xr-x 0/0 0 2026-10-25 23:32 .github/\n", ".github\n", "100", 1,
       "::error::repin-paths names a path that is refused: .github\n")

fn test_a_line_that_is_no_member_is_refused (): bool =
  true
  && _members_are("-rw-r--r-- 0/0 x 2026-10-25 23:32 fx\n", "fx\n", "100", 1,
       "::error::a line of the tar listing that is no member: -rw-r--r-- 0/0 x 2026-10-25 23:32 fx\n")
  && _members_are("-rw-r--r--\n", "fx\n", "100", 1,
       "::error::a line of the tar listing that is no member: -rw-r--r--\n")
  && _members_are("\n", "fx\n", "100", 1,
       "::error::a line of the tar listing that is no member: \n")


(* ---- the streams (#466): any size, the member limit, tarfile's slashes ---- *)

fn test_a_directory_loses_every_trailing_slash (): bool =
  true
  && _members_are("drwxr-xr-x 0/0 0 2026-10-25 23:32 fx//\n", "fx\n", "100", 0, "")
  && _members_are("drwxr-xr-x 0/0 0 2026-10-25 23:32 fx///\n-rw-r--r-- 0/0 1 2026-10-25 23:32 fx/a\n", "fx\n", "100", 0, "")
  && _members_are("drwxr-xr-x 0/0 0 2026-10-25 23:32 /\n", "fx\n", "100", 1,
       "::error::a member outside the listed paths or with a refused name: \n")

fn test_a_file_keeps_its_trailing_slash_and_is_refused (): bool =
  _members_are("-rw-r--r-- 0/0 1 2026-10-25 23:32 fx/a/\n", "fx\n", "100", 1,
    "::error::a member outside the listed paths or with a refused name: fx/a/\n")

fn test_a_size_may_have_any_number_of_digits (): bool =
  true
  && _members_are("-rw-r--r-- 0/0 000000000000000000000000000002 2026-10-25 23:32 fx\n", "fx\n", "2", 0, "")
  && _members_are("-rw-r--r-- 0/0 000000000000000000000000000002 2026-10-25 23:32 fx\n", "fx\n", "1",
       1, "::error::the repinned files are over repin-max-bytes\n")
  && _members_are("-rw-r--r-- 0/0 99999999999999999999999999 2026-10-25 23:32 fx\n", "fx\n", "100", 1,
       "::error::the repinned files are over repin-max-bytes\n")
  && _members_are("-rw-r--r-- 0/0 5 2026-10-25 23:32 fx\n", "fx\n", "0000000000000000000000000000000100", 0, "")
  && _members_are("-rw-r--r-- 0/0 5 2026-10-25 23:32 fx\n", "fx\n", "99999999999999999999999999999", 0, "")

fn test_a_size_with_a_letter_is_no_member (): bool =
  _members_are("-rw-r--r-- 0/0 1x 2026-10-25 23:32 fx\n", "fx\n", "100", 1,
    "::error::a line of the tar listing that is no member: -rw-r--r-- 0/0 1x 2026-10-25 23:32 fx\n")

(* a listing of 100000 members (about 4 MB) passes, one
   more is refused *)
fn test_a_listing_of_the_most_members_passes_and_one_more_is_refused (): bool = let
  val () = _make_repeated("build/repin-tests/rule-big-listing.txt",
    "drwxr-xr-x 0/0 0 2026-10-25 23:32 fx/\n", 100000)
  val () = _make_repeated("build/repin-tests/rule-big-listing-over.txt",
    "drwxr-xr-x 0/0 0 2026-10-25 23:32 fx/\n", 100001)
  val () = _make_file("build/repin-tests/rule-fx-paths.txt", "fx\n", 420)
in
  _members_files_are("build/repin-tests/rule-big-listing.txt", "build/repin-tests/rule-fx-paths.txt",
    "10", 0, "")
  && _members_files_are("build/repin-tests/rule-big-listing-over.txt",
       "build/repin-tests/rule-fx-paths.txt", "10", 1,
       "::error::too many members in the repinned files\n")
end

(* a paths file of 200000 lines (600000 bytes) is read whole *)
fn test_a_paths_file_of_600000_bytes_is_read (): bool = let
  val () = _make_repeated("build/repin-tests/rule-big-paths.txt", "fx\n", 200000)
  val () = _make_file("build/repin-tests/rule-one-dir.txt", "drwxr-xr-x 0/0 0 2026-10-25 23:32 fx/\n", 420)
in
  _paths_file_are("build/repin-tests/rule-big-paths.txt", 0, "")
  && _members_files_are("build/repin-tests/rule-one-dir.txt", "build/repin-tests/rule-big-paths.txt",
       "10", 0, "")
end

(* a refused path after 200000 good ones is found *)
fn test_a_refused_path_after_a_big_file_is_found (): bool = let
  val () = _make_repeated("build/repin-tests/rule-big-then-bad.txt", "fx\n", 200000)
  val () = _append_text("build/repin-tests/rule-big-then-bad.txt", "../x\n")
in
  _paths_file_are("build/repin-tests/rule-big-then-bad.txt", 1,
    "::error::repin-paths names a path that is refused: ../x\n")
end

fn test_a_name_or_a_path_over_8192_bytes_is_refused (): bool = let
  val () = _make_repeated("build/repin-tests/rule-long-line.txt", "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", 100)
in
  _paths_file_are("build/repin-tests/rule-long-line.txt", 1,
    "::error::a path of repin-paths is longer than 8192 bytes: the test -e of job repin fails for it (ENAMETOOLONG)\n")
  && _members_files_are("build/repin-tests/rule-long-line.txt", "build/repin-tests/rule-fx-paths.txt",
       "10", 1,
       "::error::a name of the tar listing is longer than 8192 bytes: its write fails (ENAMETOOLONG), so the run is red in any case\n")
end

fn test_a_name_of_exactly_8192_bytes_is_read (): bool = let
  val () = _make_repeated("build/repin-tests/rule-8192-line.txt", "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", 32)
in
  _paths_file_are("build/repin-tests/rule-8192-line.txt", 0, "")
end


(* ---- the fuel (#466): every loop ends on the end of the file; a fuel that is gone refuses ---- *)

fn test_the_units_of_a_fuel_are_a_times_base_plus_one_squared_plus_b_times_base_plus_one_plus_c (): bool =
  units_of(2, 0, 0, 0) = 0 && units_of(2, 0, 1, 1) = 4 && units_of(2, 1, 0, 0) = 9
  && units_of(2, 1, 1, 1) = 13 && units_of(5, 0, 0, 3) = 3

fn test_scan_paths_refuses_when_its_lines_are_gone (): bool = let
  val () = _plant_five_lines()
in
  _paths_fuel_are("build/repin-tests/fuel-five.txt", 0, 1, 0, 0, 0, 0, "")
  && _fuel_is_gone_in_paths("build/repin-tests/fuel-five.txt", 1)
end

fn test_members_loop_refuses_when_its_lines_are_gone (): bool = let
  val () = _plant_five_lines()
in
  _members_fuel_are("build/repin-tests/fuel-members.txt", "build/repin-tests/fuel-fx.txt", "10", 0, 1, 0, 0, 0, 0, "")
  && _fuel_is_gone_in_members("build/repin-tests/fuel-members.txt", "build/repin-tests/fuel-fx.txt", 2)
end

fn test_held_loop_refuses_when_its_lines_are_gone (): bool = let
  val () = _plant_five_lines()
in
  _members_fuel_are("build/repin-tests/fuel-dir.txt", "build/repin-tests/fuel-five.txt", "10", 0, 1, 0, 0, 0, 0, "")
  && _fuel_is_gone_in_members("build/repin-tests/fuel-dir.txt", "build/repin-tests/fuel-five.txt", 3)
end

fn test_holds_loop_refuses_when_its_lines_are_gone (): bool = let
  val () = _plant_five_lines()
in
  _members_fuel_are("build/repin-tests/fuel-holds.txt", "build/repin-tests/fuel-fx.txt", "10", 0, 1, 0, 0, 0, 0, "")
  && _fuel_is_gone_in_members("build/repin-tests/fuel-holds.txt", "build/repin-tests/fuel-fx.txt", 4)
end

fn test_under_loop_refuses_when_its_lines_are_gone (): bool = let
  val () = _plant_five_lines()
in
  _members_fuel_are("build/repin-tests/fuel-dirs.txt", "build/repin-tests/fuel-under-paths.txt", "10", 0, 1, 0, 0, 0, 0, "")
  && _fuel_is_gone_in_members("build/repin-tests/fuel-dirs.txt", "build/repin-tests/fuel-under-paths.txt", 5)
end

fn test_scan_paths_refuses_when_its_reads_are_gone (): bool = let
  val () = _plant_five_lines()
in
  _paths_fuel_are("build/repin-tests/fuel-abcde.txt", 0, 1, 0, 0, 0, 0, "")
  && _fuel_is_gone_in_paths("build/repin-tests/fuel-abcde.txt", 6)
end

fn test_members_loop_refuses_when_its_reads_are_gone (): bool = let
  val () = _plant_five_lines()
in _fuel_is_gone_in_members("build/repin-tests/fuel-dir.txt", "build/repin-tests/fuel-fx.txt", 7) end

fn test_held_loop_refuses_when_its_reads_are_gone (): bool = let
  val () = _plant_five_lines()
in _fuel_is_gone_in_members("build/repin-tests/fuel-dir.txt", "build/repin-tests/fuel-fx.txt", 8) end

fn test_holds_loop_refuses_when_its_reads_are_gone (): bool = let
  val () = _plant_five_lines()
in _fuel_is_gone_in_members("build/repin-tests/fuel-dir.txt", "build/repin-tests/fuel-fx.txt", 9) end

fn test_under_loop_refuses_when_its_reads_are_gone (): bool = let
  val () = _plant_five_lines()
in _fuel_is_gone_in_members("build/repin-tests/fuel-dir.txt", "build/repin-tests/fuel-fx.txt", 10) end

(* base 2, the fuel (0, 1, 1) is 4 units: 3 lines are read and the end of the file, a 4th
   line is one unit too many *)
fn test_the_fuel_carries_from_c_to_b (): bool = let
  val () = _make_file("build/repin-tests/fuel-three.txt", "fx\nfx\nfx\n", 420)
  val () = _make_file("build/repin-tests/fuel-four.txt", "fx\nfx\nfx\nfx\n", 420)
in
  _paths_fuel_are("build/repin-tests/fuel-three.txt", 1, 2, 0, 1, 1, 0, "")
  && _paths_fuel_are("build/repin-tests/fuel-four.txt", 1, 2, 0, 1, 1, 1,
       "::error::the stream is longer than the fuel\n")
end

(* base 2, (1, 0, 0) is 9 units: 8 lines pass, 9 do not *)
fn test_the_fuel_carries_from_b_to_a (): bool = let
  val () = _make_repeated("build/repin-tests/fuel-eight.txt", "fx\n", 8)
  val () = _make_repeated("build/repin-tests/fuel-nine.txt", "fx\n", 9)
in
  _paths_fuel_are("build/repin-tests/fuel-eight.txt", 1, 2, 1, 0, 0, 0, "")
  && _paths_fuel_are("build/repin-tests/fuel-nine.txt", 1, 2, 1, 0, 0, 1,
       "::error::the stream is longer than the fuel\n")
end

fn test_a_last_line_without_a_newline_is_read_on_the_paths (): bool = let
  val () = _make_file("build/repin-tests/last-paths.txt", "fx", 420)
in _paths_file_are("build/repin-tests/last-paths.txt", 0, "") end

fn test_a_last_line_without_a_newline_is_read_on_the_listing (): bool = let
  val () = _make_file("build/repin-tests/last-listing.txt", "drwxr-xr-x 0/0 0 2026-10-25 23:32 fx/", 420)
  val () = _make_file("build/repin-tests/last-fx.txt", "fx\n", 420)
in
  _members_files_are("build/repin-tests/last-listing.txt", "build/repin-tests/last-fx.txt", "10", 0, "")
end

fn test_blank_lines_of_the_paths_are_skipped_by_every_loop (): bool = let
  val () = _make_file("build/repin-tests/blank-paths.txt", "\nfx\n\n\n", 420)
  val () = _make_file("build/repin-tests/blank-listing.txt",
    "drwxr-xr-x 0/0 0 2026-10-25 23:32 fx/\n-rw-r--r-- 0/0 1 2026-10-25 23:32 fx/a\n", 420)
  val () = _make_file("build/repin-tests/blank-outside.txt", "-rw-r--r-- 0/0 1 2026-10-25 23:32 zz\n", 420)
in
  _paths_file_are("build/repin-tests/blank-paths.txt", 0, "")
  && _members_files_are("build/repin-tests/blank-listing.txt", "build/repin-tests/blank-paths.txt", "10", 0, "")
  && _members_files_are("build/repin-tests/blank-outside.txt", "build/repin-tests/blank-paths.txt", "10", 1,
       "::error::a member outside the listed paths or with a refused name: zz\n")
end

fn test_a_member_equal_to_a_listed_path_is_accepted (): bool = let
  val () = _make_file("build/repin-tests/equal-listing.txt", "-rw-r--r-- 0/0 1 2026-10-25 23:32 fx\n", 420)
  val () = _make_file("build/repin-tests/equal-paths.txt", "fx\n", 420)
in _members_files_are("build/repin-tests/equal-listing.txt", "build/repin-tests/equal-paths.txt", "10", 0, "") end

(* ---- the sizes (#466): exact digit strings, the room, any length ---- *)

fn test_a_size_and_a_cap_of_18_digits_compare_exactly (): bool =
  _members_are("-rw-r--r-- 0/0 180000000000000000 2026-10-25 23:32 fx\n", "fx\n", "160000000000000000", 1,
    "::error::the repinned files are over repin-max-bytes\n")
  && _members_are("-rw-r--r-- 0/0 150000000000000000 2026-10-25 23:32 fx\n", "fx\n", "160000000000000000", 0, "")
  && _members_are("-rw-r--r-- 0/0 160000000000000001 2026-10-25 23:32 fx\n", "fx\n", "160000000000000000", 1,
       "::error::the repinned files are over repin-max-bytes\n")

fn test_a_size_equal_to_the_cap_is_accepted (): bool =
  _members_are("-rw-r--r-- 0/0 5 2026-10-25 23:32 fx\n", "fx\n", "5", 0, "")
  && _members_are("-rw-r--r-- 0/0 6 2026-10-25 23:32 fx\n", "fx\n", "5", 1,
       "::error::the repinned files are over repin-max-bytes\n")

fn test_leading_zeros_do_not_count (): bool =
  _members_are("-rw-r--r-- 0/0 0005 2026-10-25 23:32 fx\n", "fx\n", "5", 0, "")
  && _members_are("-rw-r--r-- 0/0 5 2026-10-25 23:32 fx\n", "fx\n", "0005", 0, "")
  && _members_are("-rw-r--r-- 0/0 0006 2026-10-25 23:32 fx\n", "fx\n", "0005", 1,
       "::error::the repinned files are over repin-max-bytes\n")
  && _members_are("-rw-r--r-- 0/0 0 2026-10-25 23:32 fx\n", "fx\n", "0", 0, "")

fn test_a_size_with_more_digits_than_the_room_is_over_the_cap (): bool =
  _members_are("-rw-r--r-- 0/0 1000 2026-10-25 23:32 fx\n", "fx\n", "100", 1,
    "::error::the repinned files are over repin-max-bytes\n")
  && _members_are("-rw-r--r-- 0/0 1000000000000000000 2026-10-25 23:32 fx\n", "fx\n", "999999999999999999", 1,
       "::error::the repinned files are over repin-max-bytes\n")

(* the room 1000: 1 leaves 999 (a borrow across three digits), 999 leaves 0, one more is over *)
fn test_sizes_add_up_exactly_across_a_borrow (): bool =
  _members_are("drwxr-xr-x 0/0 0 2026-10-25 23:32 fx/\n-rw-r--r-- 0/0 1 2026-10-25 23:32 fx/a\n-rw-r--r-- 0/0 999 2026-10-25 23:32 fx/b\n", "fx\n", "1000", 0, "")
  && _members_are("drwxr-xr-x 0/0 0 2026-10-25 23:32 fx/\n-rw-r--r-- 0/0 1 2026-10-25 23:32 fx/a\n-rw-r--r-- 0/0 999 2026-10-25 23:32 fx/b\n-rw-r--r-- 0/0 1 2026-10-25 23:32 fx/c\n", "fx\n", "1000", 1,
       "::error::the repinned files are over repin-max-bytes\n")

fn test_a_directory_adds_no_size (): bool =
  _members_are("drwxr-xr-x 0/0 5 2026-10-25 23:32 fx/\n-rw-r--r-- 0/0 1 2026-10-25 23:32 fx/a\n", "fx\n", "1", 0, "")

fn test_a_cap_of_4097_digits_is_exact (): bool = let
  val () = _make_file("build/repin-tests/cap-paths.txt", "fx\n", 420)
  val () = _make_sized_listing("build/repin-tests/cap-listing-below.txt", "", "9", 4096)
  val () = _make_sized_listing("build/repin-tests/cap-listing-above.txt", "2", "0", 4096)
  val () = _make_sized_listing("build/repin-tests/cap-listing-equal.txt", "1", "0", 4096)
in
  _members_long_cap_are("build/repin-tests/cap-listing-below.txt", "build/repin-tests/cap-paths.txt", 49, 48, 4096, 0, "")
  && _members_long_cap_are("build/repin-tests/cap-listing-equal.txt", "build/repin-tests/cap-paths.txt", 49, 48, 4096, 0, "")
  && _members_long_cap_are("build/repin-tests/cap-listing-above.txt", "build/repin-tests/cap-paths.txt", 49, 48, 4096, 1,
       "::error::the repinned files are over repin-max-bytes\n")
end

fn test_a_cap_beyond_the_room_is_unlimited (): bool = let
  val () = _make_file("build/repin-tests/cap-paths.txt", "fx\n", 420)
  val () = _make_sized_listing("build/repin-tests/cap-listing-big.txt", "", "9", 8000)
in
  _members_long_cap_are("build/repin-tests/cap-listing-big.txt", "build/repin-tests/cap-paths.txt", 49, 48, 8200, 0, "")
end

end
