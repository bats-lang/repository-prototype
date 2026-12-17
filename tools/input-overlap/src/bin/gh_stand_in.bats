(* gh_stand_in -- the `gh` of input-overlap's tests of old-commit (bats-lang/repository-prototype#1059):
   the tests run write_old_commit with this program in gh's place, at the time
   2026-12-10T10:00:00Z. It answers only the call old-commit makes for the repository
   bats-lang/example, until 2026-12-09T10:00:00Z, by the base's sha: 1111... has a commit one cycle
   before (it prints 0123456789abcdef0123456789abcdef01234567), 2222... has none (an empty line, what
   gh prints for --jq '.[0].sha // ""' of an empty list), 3333... is answered with a line that is
   no sha. Any other call, a time or an argument off by a byte, is refused: exit 1. Keyword:
   input-overlap cycle tests. *)

#include "share/atspre_staload.hats"

#use array as A
#use builder as B
#use env as E
#use result as R

staload "support.sats"

(* The arguments of the call old-commit makes for that base, each with the zero byte that ends it *)
fn _call {base_len:nat | base_len <= 40} (base: string base_len)
  : @([l:agz] $A.arr(byte, l, $B.BUILDER_CAP), [k:nat | k <= $B.BUILDER_CAP] int k) = let
  var b : $B.builder(0) = $B.create()
  val () = $B.bput(b, "api")
  val () = $B.put_byte(b, 0)
  val () = $B.bput(b, "repos/bats-lang/example/commits?sha=")
  val () = $B.bput(b, base)
  val () = $B.bput(b, "&until=2026-12-09T10:00:00Z&per_page=1")
  val () = $B.put_byte(b, 0)
  val () = $B.bput(b, "--jq")
  val () = $B.put_byte(b, 0)
  val () = $B.bput(b, ".[0].sha // \"\"")
  val () = $B.put_byte(b, 0)
in $B.to_arr(b) end

(* Whether args[start, stop) are the call for that base *)
fn _is_call {l:agz}{n:pos}{stop:nat | stop <= n}{start:nat | start <= stop}{base_len:nat | base_len <= 40}
  (args: !$A.borrow(byte, l, n), start: int start, stop: int stop, base: string base_len): bool = let
  val @(array, used) = _call(base)
  val @(frozen, view) = $A.freeze<byte>(array)
  val same = spans_equal(args, start, stop, view, 0, used)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in same end

implement main0 () = let
  val buffer = $A.alloc<byte>(4096)
  val [args_len:int] args_len = $R.option_unwrap_or<[count:nat | count <= 4096] int count>($E.args_read(buffer, 4096), 0): [count:nat | count <= 4096] int count
  val @(frozen, view) = $A.freeze<byte>(buffer)
  val program_stop = find_byte(view, args_len, 0, 0)
  val start = (if program_stop < args_len then program_stop + 1 else args_len): [s:nat | s <= args_len] int s
  val answer =
    (if _is_call(view, start, args_len, "1111111111111111111111111111111111111111") then 1
     else if _is_call(view, start, args_len, "2222222222222222222222222222222222222222") then 2
     else if _is_call(view, start, args_len, "3333333333333333333333333333333333333333") then 3
     else 0): int
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in
  if answer = 1 then println! ("0123456789abcdef0123456789abcdef01234567")
  else if answer = 2 then print_newline()
  else if answer = 3 then println! ("not a sha")
  else let
    val () = prerrln! ("gh_stand_in: not the call old-commit makes")
  in exit_void(1) end
end
