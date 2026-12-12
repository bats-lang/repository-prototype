(* cycle -- the commit of one relock cycle ago (bats-lang/repository-prototype#1059), the third
   checkout of input-overlap-check.yml. Keyword: input-overlap cycle.

   The commit is the newest of the base's history that is at least one relock cycle (24 hours)
   older than now: GitHub's list of commits from the base (`gh api
   repos/<repository>/commits?sha=<base>&until=<now - 24 hours>&per_page=1`, a third-party tool
   used as it is), its first sha or none. It is written to the step's output file as the line
   sha=<the commit>, or sha= when the history is younger than a cycle (then nothing was marked a
   cycle ago). The time is the wall clock's (process's wall_now), read by the caller and given
   here, so a test gives its own.

   Bounds: the answer of gh is read into one builder (BUILDER_CAP bytes; a longer one is refused,
   never cut) and must be one line, a sha of 40 lowercase hex digits or nothing. The time is
   written as YYYY-MM-DDTHH:MM:SSZ only for a day from 1970-01-01 to 9999-12-31; another is
   refused. *)

#include "share/atspre_staload.hats"

#use array as A
#use arith as AR
#use builder as B
#use list as L
#use process as P
#use result as R

staload "support.sats"

(* One relock cycle, in seconds *)
macdef _CYCLE_SECONDS = 86400LL

(* The days from 1970-01-01 to 10000-01-01: a day at or past it has no four-digit year *)
macdef _DAYS_TO_YEAR_10000 = 2932897LL

(* x as an int, for 0 <= x < 2^31: k's bits set from bit (a power of two) down to 1, each kept
   when k stays at most x. The C runtime defines no llint to int conversion (process's clock
   section), so only int to llint is used. *)
fun _small_from {count:nat} .<count>. (x: llint, k: int, bit: int, count: int count): int = let
  val tried = k + bit
  val kept = (if g0int2int_int_llint(tried) <= x then tried else k): int
in
  if count <= 0 then kept else _small_from(x, kept, bit / 2, count - 1)
end

fn _small (x: llint): int = _small_from(x, 0, 1073741824, 30)

(* The digit d (0 to 9) appended *)
fn _digit {n:nat | n < $B.BUILDER_CAP} (out: !$B.builder(n) >> $B.builder(n + 1), d: int): void =
  $B.put_byte(out, $AR.low_byte(48 + d))

(* x (0 to 99) as two digits *)
fn _two {n:nat | n + 2 <= $B.BUILDER_CAP} (out: !$B.builder(n) >> $B.builder(n + 2), x: int): void = let
  val () = _digit(out, x / 10)
in _digit(out, x % 10) end

(* The day (days since 1970-01-01, under 2932897) and the second of that day (under 86400) as
   YYYY-MM-DDTHH:MM:SSZ. The date is the proleptic Gregorian calendar's, by Howard Hinnant's
   civil_from_days (the days from 0000-03-01, in eras of 400 years). *)
fn _put_utc {n:nat | n + 20 <= $B.BUILDER_CAP}
  (out: !$B.builder(n) >> $B.builder(n + 20), day: int, second: int): void = let
  val z = day + 719468
  val era = z / 146097
  val day_of_era = z - era * 146097
  val year_of_era = (day_of_era - day_of_era / 1460 + day_of_era / 36524 - day_of_era / 146096) / 365
  val day_of_year = day_of_era - (365 * year_of_era + year_of_era / 4 - year_of_era / 100)
  val month_from_march = (5 * day_of_year + 2) / 153
  val day_of_month = day_of_year - (153 * month_from_march + 2) / 5 + 1
  val month = (if month_from_march < 10 then month_from_march + 3 else month_from_march - 9): int
  val january_or_february = (if month <= 2 then 1 else 0): int
  val year = year_of_era + era * 400 + january_or_february
  val () = _two(out, year / 100)
  val () = _two(out, year % 100)
  val () = $B.bput(out, "-")
  val () = _two(out, month)
  val () = $B.bput(out, "-")
  val () = _two(out, day_of_month)
  val () = $B.bput(out, "T")
  val () = _two(out, second / 3600)
  val () = $B.bput(out, ":")
  val () = _two(out, (second / 60) % 60)
  val () = $B.bput(out, ":")
  val () = _two(out, second % 60)
in $B.bput(out, "Z") end

(* Whether the time one relock cycle before now (seconds since 1970-01-01 UTC) is from
   1970-01-01 to 9999-12-31, the days put_cycle_before writes *)
#pub fn cycle_in_range (now_seconds: llint): bool

implement cycle_in_range (now_seconds) = let
  val then_seconds = now_seconds - _CYCLE_SECONDS
in
  if then_seconds < 0LL then false else then_seconds / _CYCLE_SECONDS < _DAYS_TO_YEAR_10000
end

(* One relock cycle before now (seconds since 1970-01-01 UTC) appended as YYYY-MM-DDTHH:MM:SSZ,
   the seconds of now kept (as `date -u -d '24 hours ago'` does): true; false, and nothing
   appended, when it is not cycle_in_range *)
#pub fn put_cycle_before {n:nat | n + 20 <= $B.BUILDER_CAP}
  (now_seconds: llint, out: !$B.builder(n) >> [m:nat | n <= m; m <= n + 20] $B.builder(m)): bool

implement put_cycle_before (now_seconds, out) =
  if cycle_in_range(now_seconds) then let
    val then_seconds = now_seconds - _CYCLE_SECONDS
    val days = then_seconds / _CYCLE_SECONDS
    val () = _put_utc(out, _small(days), _small(then_seconds - days * _CYCLE_SECONDS))
  in true end
  else false

(* The text as one argument of a run *)
fn _arg_text {text_len:nat | text_len <= 524288} (text: string text_len): $P.arg_entry = let
  var b : $B.builder(0) = $B.create()
  val () = $B.bput(b, text)
  val @(array, used) = $B.to_arr(b)
in @(array, used) end

(* The chunks appended to out, then freed: true, or false at the first chunk that would take the
   builder past its capacity (nothing is cut) *)
fun _into {chunk_count:nat}{m:nat | m <= 524288} .<chunk_count>.
  (chunks: $B.rope_sized_list(chunk_count), out: !$B.builder(m) >> $B.builder_v): bool =
  case+ chunks of
  | ~$B.rope_sized_nil() => true
  | ~$B.rope_sized_cons(chunk, used, rest) =>
    if $B.length(out) + used > 524288 then let
      val () = $A.free<byte>(chunk)
      val () = $B.rope_sized_list_free(rest)
    in false end
    else let
      val @(frozen, view) = $A.freeze<byte>(chunk)
      val () = put_range(view, 0, used, out)
      val () = $A.drop<byte>(frozen, view)
      val () = $A.free<byte>($A.thaw<byte>(frozen))
    in _into(rest, out) end

fun _hex_from {l:agz}{n:pos}{stop:nat | stop <= n}{at:nat | at <= stop} .<stop - at>.
  (bytes: !$A.borrow(byte, l, n), at: int at, stop: int stop): bool =
  if at >= stop then true
  else let
    val c = byte2int0($A.read<byte>(bytes, at))
  in
    if (c >= 48 && c <= 57) || (c >= 97 && c <= 102) then _hex_from(bytes, at + 1, stop)
    else false
  end

(* Whether bytes[start, stop) is a commit's sha: 40 lowercase hex digits *)
#pub fn is_sha {l:agz}{n:pos}{stop:nat | stop <= n}{start:nat | start <= stop}
  (bytes: !$A.borrow(byte, l, n), start: int start, stop: int stop): bool

implement is_sha (bytes, start, stop) =
  if stop - start = 40 then _hex_from(bytes, start, stop) else false

(* bytes[start, stop) as one argument: the path of a file, copied into an array of its own *)
fn _path_of {l:agz}{n:pos | n <= 4096}{start,stop:nat | start <= stop; stop <= n}
  (bytes: !$A.borrow(byte, l, n), start: int start, stop: int stop)
  : @([m:agz] $A.arr(byte, m, $B.BUILDER_CAP), [k:nat | k <= 4096] int k) = let
  var path : $B.builder(0) = $B.create()
  val () = put_range(bytes, start, stop, path)
in $B.to_arr(path) end

(* The line sha=<bytes[start, stop)> appended to the file at args[output_start, output_stop): whether
   it was written whole *)
fn _write_answer {l:agz}{n:pos | n <= 4096}{os,oe:nat | os <= oe; oe <= n}
  {al:agz}{an:pos}{answer_begin,answer_end:nat | answer_begin <= answer_end; answer_end <= an}
  (args: !$A.borrow(byte, l, n), output_start: int os, output_stop: int oe,
   answer: !$A.borrow(byte, al, an), answer_start: int answer_begin, answer_stop: int answer_end): bool = let
  var text : $B.sized_rope = $B.sized_rope_create()
  val () = $B.sized_rope_bput(text, "sha=")
  val () = $B.sized_rope_copy(text, answer, answer_start, answer_stop)
  val () = $B.sized_rope_bput(text, "\n")
  val @(path_array, path_len) = _path_of(args, output_start, output_stop)
  val @(path_frozen, path_view) = $A.freeze<byte>(path_array)
  val written = append_rope_file(path_view, path_len, text)
  val () = $A.drop<byte>(path_frozen, path_view)
  val () = $A.free<byte>($A.thaw<byte>(path_frozen))
in written end

(* Why old-commit wrote nothing: each reason a constructor of its own, its words made by
   put_old_commit_failure alone (text-lint reporting) *)
#pub datavtype old_commit_failure =
  | Old_commit_bad_arguments
  | Old_commit_time_out_of_range
  | Old_commit_run_failed
  | Old_commit_answer_too_long
  | Old_commit_not_one_sha
  | Old_commit_not_written
  | Old_commit_clock_failed of int
  | Old_commit_clock_unexpected

(* The words of the failure, appended to out; the failure is consumed *)
#pub fn put_old_commit_failure {n:nat | n + 160 <= $B.BUILDER_CAP}
  (failure: old_commit_failure, out: !$B.builder(n) >> [m:nat | n <= m; m <= n + 160] $B.builder(m)): void

implement put_old_commit_failure (failure, out) =
  case+ failure of
  | ~Old_commit_bad_arguments() =>
    $B.bput(out, "input-overlap: old-commit takes a repository (owner/name) and the base's sha of 40 hex digits")
  | ~Old_commit_time_out_of_range() =>
    $B.bput(out, "input-overlap: the wall clock reads a time whose cycle before is not between 1970 and 9999")
  | ~Old_commit_run_failed() => $B.bput(out, "input-overlap: gh did not answer")
  | ~Old_commit_answer_too_long() => $B.bput(out, "input-overlap: gh answered more than the check reads")
  | ~Old_commit_not_one_sha() => $B.bput(out, "input-overlap: gh answered what is not one sha or nothing:")
  | ~Old_commit_not_written() => $B.bput(out, "input-overlap: the output file could not be written")
  | ~Old_commit_clock_failed(error) => let
      val () = $B.bput(out, "input-overlap: the wall clock could not be read, errno ")
    in $B.put_int(out, error) end
  | ~Old_commit_clock_unexpected() =>
    $B.bput(out, "input-overlap: the wall clock answered nanoseconds outside a second")

(* The words of the failure on a line of standard output: the exit status, 1 *)
fn _fail (failure: old_commit_failure): int = let
  var out : $B.builder(0) = $B.create()
  val () = put_old_commit_failure(failure, out)
  val @(array, used) = $B.to_arr(out)
  val @(frozen, view) = $A.freeze<byte>(array)
  val () = print_range(view, 0, used)
  val () = print_newline()
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in 1 end

(* The standard output of gh read into one builder: whether it was read whole, and the bytes *)
fn _read_output (output: $B.sized_rope)
  : @(bool, [l:agz] $A.arr(byte, l, $B.BUILDER_CAP), [k:nat | k <= $B.BUILDER_CAP] int k) = let
  var out : $B.builder(0) = $B.create()
  val ended = _into($B.sized_rope_chunks(output), out)
  val @(array, used) = $B.to_arr(out)
in @(ended, array, used) end

(* gh's answer, bytes[0, used), judged and written: 0, or 1 with the reason (_fail) *)
fn _answer {l:agz}{n:pos | n <= 4096}{os,oe:nat | os <= oe; oe <= n}
  {bl:agz}{bn:pos}{used:nat | used <= bn}
  (args: !$A.borrow(byte, l, n), output_start: int os, output_stop: int oe,
   bytes: !$A.borrow(byte, bl, bn), used: int used): int = let
  val line_stop = find_byte(bytes, used, 0, 10)
  val one_line = line_stop + 1 >= used
in
  if one_line && (line_stop = 0 || is_sha(bytes, 0, line_stop)) then
    if _write_answer(args, output_start, output_stop, bytes, 0, line_stop) then let
      val () =
        if line_stop = 0 then println! ("input-overlap: no commit of the base's history is one relock cycle old")
        else let
          val () = print! ("input-overlap: the commit of one relock cycle ago is ")
          val () = print_range(bytes, 0, line_stop)
        in print_newline() end
    in 0 end
    else _fail(Old_commit_not_written())
  else let
    val status = _fail(Old_commit_not_one_sha())
    val () = print_range(bytes, 0, used)
  in status end
end

(* The address gh is asked: repos/<repository>/commits?sha=<base>&until=<now - 24 hours>&per_page=1 *)
fn _address {l:agz}{n:pos | n <= 4096}{rs,re,bs,be:nat | rs <= re; re <= n; bs <= be; be <= n}
  (args: !$A.borrow(byte, l, n), repository_start: int rs, repository_stop: int re,
   base_start: int bs, base_stop: int be, now_seconds: llint): $P.arg_entry = let
  var address : $B.builder(0) = $B.create()
  val () = $B.bput(address, "repos/")
  val () = put_range(args, repository_start, repository_stop, address)
  val () = $B.bput(address, "/commits?sha=")
  val () = put_range(args, base_start, base_stop, address)
  val () = $B.bput(address, "&until=")
  val _ = put_cycle_before(now_seconds, address)
  val () = $B.bput(address, "&per_page=1")
  val @(array, used) = $B.to_arr(address)
in @(array, used) end

(* old-commit: runs program (gh, or a stand-in in the tests) as
     program api repos/<repository>/commits?sha=<base>&until=<now - 24 hours>&per_page=1 --jq '.[0].sha // ""'
   with args[repository_start, repository_stop) the repository (owner/name), args[base_start,
   base_stop) the base's sha and now_seconds the time, and appends sha=<its answer> to the file at
   args[output_start, output_stop) (GitHub's $GITHUB_OUTPUT): the exit status, 0 when it was
   written, else 1 with the reason (a base that is no sha, a time out of range, a run of gh that
   failed, an answer that is not one sha or nothing, a file not written) and nothing written. *)
#pub fn write_old_commit {program_len:nat | program_len < 524288}
  {l:agz}{n:pos | n <= 4096}
  {rs,re,bs,be,os,oe:nat | rs <= re; re <= n; bs <= be; be <= n; os <= oe; oe <= n}
  (program: string program_len, args: !$A.borrow(byte, l, n),
   repository_start: int rs, repository_stop: int re, base_start: int bs, base_stop: int be,
   output_start: int os, output_stop: int oe, now_seconds: llint): int

implement write_old_commit (program, args, repository_start, repository_stop, base_start, base_stop,
                            output_start, output_stop, now_seconds) =
  if repository_start >= repository_stop || not(is_sha(args, base_start, base_stop)) then
    _fail(Old_commit_bad_arguments())
  else if not(cycle_in_range(now_seconds)) then _fail(Old_commit_time_out_of_range())
  else let
    val argv = $L.list_vt_cons(_arg_text("api"),
                 $L.list_vt_cons(_address(args, repository_start, repository_stop, base_start, base_stop, now_seconds),
                 $L.list_vt_cons(_arg_text("--jq"), $L.list_vt_cons(_arg_text(".[0].sha // \"\""), $L.list_vt_nil()))))
  in
    case+ $P.run_or_fail(program, argv) of
    | ~$R.err(failure) => let
        val status = _fail(Old_commit_run_failed())
        val () = print_rope($P.run_failure_message(failure))
      in status end
    | ~$R.ok(output) => let
        val @(whole, array, used) = _read_output(output)
        val @(frozen, view) = $A.freeze<byte>(array)
        val status =
          (if whole then _answer(args, output_start, output_stop, view, used)
           else _fail(Old_commit_answer_too_long())): int
        val () = $A.drop<byte>(frozen, view)
        val () = $A.free<byte>($A.thaw<byte>(frozen))
      in status end
  end

(* old-commit at the wall clock's reading: write_old_commit at its seconds, else 1 with the reason *)
#pub fn old_commit_at {program_len:nat | program_len < 524288}
  {l:agz}{n:pos | n <= 4096}
  {rs,re,bs,be,os,oe:nat | rs <= re; re <= n; bs <= be; be <= n; os <= oe; oe <= n}
  (program: string program_len, args: !$A.borrow(byte, l, n),
   repository_start: int rs, repository_stop: int re, base_start: int bs, base_stop: int be,
   output_start: int os, output_stop: int oe, reading: $P.wall_reading): int

implement old_commit_at (program, args, repository_start, repository_stop, base_start, base_stop,
                         output_start, output_stop, reading) =
  case+ reading of
  | ~$P.wall_at(seconds, _) =>
    write_old_commit(program, args, repository_start, repository_stop, base_start, base_stop,
      output_start, output_stop, seconds)
  | ~$P.wall_failed(error) => _fail(Old_commit_clock_failed(error))
  | ~$P.wall_unexpected(_, _) => _fail(Old_commit_clock_unexpected())
