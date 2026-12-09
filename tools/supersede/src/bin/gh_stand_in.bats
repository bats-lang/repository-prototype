(* gh_stand_in -- the `gh` of supersede's tests (bats-lang/repository-prototype#522): the test
   puts a copy of it named gh in a directory on PATH and runs supersede there. Every call is
   appended to the file gh-calls.txt of its current directory as one line, its arguments joined
   by spaces (the last argument's zero byte is not one). It exits 1 when the file gh-fail exists.
   `gh run list ... --status queued` prints the file runs-queued.json and `--status in_progress`
   the file runs-in_progress.json (nothing when there is none). `gh run cancel ID` exits 1
   when the file cancel-fail-ID exists (a run that finished), else nothing. *)

#include "share/atspre_staload.hats"

#use array as A
#use arith as AR
#use builder as B
#use env as E
#use result as R

staload "support.sats"

(* args[at, stop) written to out, a zero byte as a space *)
fun _spaced {l:agz}{n:pos}{stop:nat | stop <= n}{at:nat | at <= stop}{m:nat | m + (stop - at) <= 524288} .<stop - at>.
  (args: !$A.borrow(byte, l, n), stop: int stop, at: int at, out: !$B.builder(m) >> $B.builder(m + (stop - at))): void =
  if at >= stop then ()
  else let
    val byte_value = byte2int0($A.read<byte>(args, at))
    val () = $B.put_char(out, $AR.low_byte(if byte_value = 0 then 32 else byte_value))
  in _spaced(args, stop, at + 1, out) end

fn _without_last {len:nat | len <= 4096} (len: int len): [shorter:nat | shorter <= len] int shorter =
  if len > 0 then len - 1 else 0

(* The place after the zero byte that ends the argument that starts at from, or the end *)
fn _after_first_from {l:agz}{n:pos}{args_len:nat | args_len <= n}{from:nat | from <= args_len}
  (args: !$A.borrow(byte, l, n), args_len: int args_len, from: int from): [after:nat | after <= args_len] int after = let
  val stop = find_byte(args, args_len, from, 0)
in if stop >= args_len then args_len else stop + 1 end

(* The file at a constant path, printed (nothing when it is not there) *)
fn _print_file {path_len:nat | path_len < 4096} (path: string path_len): void = let
  var text : $B.builder(0) = $B.create()
  val @(_, _) = read_constant(path, text)
  val @(text_array, text_len) = $B.to_arr(text)
  val @(text_frozen, text_view) = $A.freeze<byte>(text_array)
  val () = print_range(text_view, 0, text_len)
  val () = $A.drop<byte>(text_frozen, text_view)
  val () = $A.free<byte>($A.thaw<byte>(text_frozen))
in () end

implement main0 () = let
  val buffer = $A.alloc<byte>(4096)
  val [args_len:int] args_len = (case+ $E.args_read(buffer, 4096) of | ~$R.some(count) => count | ~$R.none() => 0): [count:nat | count <= 4096] int count
  val @(args_frozen, args_view) = $A.freeze<byte>(buffer)
  var record : $B.builder(0) = $B.create()
  val () = _spaced(args_view, _without_last(args_len), 0, record)
  val () = $B.bput(record, "\n")
  val @(record_array, record_len) = $B.to_arr(record)
  val @(record_frozen, record_view) = $A.freeze<byte>(record_array)
  var calls_path : $B.builder(0) = $B.create()
  val () = $B.bput(calls_path, "gh-calls.txt")
  val @(calls_array, calls_len) = $B.to_arr(calls_path)
  val @(calls_frozen, calls_view) = $A.freeze<byte>(calls_array)
  val _ = write_file(calls_view, calls_len, record_view, record_len, true)
  val () = $A.drop<byte>(calls_frozen, calls_view)
  val () = $A.free<byte>($A.thaw<byte>(calls_frozen))
  val is_queued = output_has(record_view, record_len, "run list ") && output_has(record_view, record_len, " --status queued ")
  val is_progress = output_has(record_view, record_len, "run list ") && output_has(record_view, record_len, " --status in_progress ")
  val is_cancel = output_has(record_view, record_len, "run cancel ")
  val () = $A.drop<byte>(record_frozen, record_view)
  val () = $A.free<byte>($A.thaw<byte>(record_frozen))
  (* gh run cancel ID: the third argument after gh is the id *)
  val id_start = _after_first_from(args_view, args_len, _after_first_from(args_view, args_len, _after_first_from(args_view, args_len, 0)))
  val id_stop = find_byte(args_view, args_len, id_start, 0)
  var fail_path : $B.builder(0) = $B.create()
  val () = $B.bput(fail_path, "cancel-fail-")
  val () = put_range(args_view, id_start, id_stop, fail_path)
  val @(fail_array, fail_len) = $B.to_arr(fail_path)
  val @(fail_frozen, fail_view) = $A.freeze<byte>(fail_array)
  var probe : $B.builder(0) = $B.create()
  val @(probe_end, _) = read_file(fail_view, fail_len, probe)
  val () = $B.builder_free(probe)
  val cancel_fails = (case+ probe_end of | Read_whole() => true | Read_too_long() => true | Read_failed() => false): bool
  val () = $A.drop<byte>(fail_frozen, fail_view)
  val () = $A.free<byte>($A.thaw<byte>(fail_frozen))
  val () = $A.drop<byte>(args_frozen, args_view)
  val () = $A.free<byte>($A.thaw<byte>(args_frozen))
in
  if constant_exists("gh-fail") then exit_void(1)
  else if is_cancel then (if cancel_fails then exit_void(1) else ())
  else if is_queued then _print_file("runs-queued.json")
  else if is_progress then _print_file("runs-in_progress.json")
  else ()
end
