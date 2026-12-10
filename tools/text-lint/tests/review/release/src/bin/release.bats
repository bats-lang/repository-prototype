(* release -- a package of text-lint's review tests (bats-lang/repository-prototype#940) whose
   words mutant type-checks and builds for debug but not for release: the C defines Answer, the
   name the mutant calls, only when it is not optimized. It needs C, so it is unsafe; a safe
   package's change that type-checks always builds. Keyword: text-lint review. *)

#include "share/atspre_staload.hats"

$UNSAFE begin
%{
int answer(int x) { return x; }
#ifndef __OPTIMIZE__
int Answer(int x) { return x; }
#endif
%}

datatype shade = Light | Dark

fn shade_of (s: shade): int =
  case+ s of
  | Light() => $extfcall(int, "answer", 1)
  | Dark() => 2
end

implement main0 () = println! (shade_of(Light()))
