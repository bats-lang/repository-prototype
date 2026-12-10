(* review-unrunnable -- a package of text-lint's review tests (bats-lang/repository-prototype#940)
   whose tests/static/run.sh is not executable, so its run cannot be judged. Keyword: text-lint review. *)

#include "share/atspre_staload.hats"

#pub datatype shade = Light | Dark

#pub fn shade_of (s: shade): int

implement shade_of (s) =
  case+ s of
  | Light() => 1
  | Dark() => 2

$UNITTEST.run begin

fn test_dark_is_two (): bool = shade_of(Dark()) = 2

end
