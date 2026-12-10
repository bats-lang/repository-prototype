(* review-failing -- a package of text-lint's review tests (bats-lang/repository-prototype#940)
   whose test fails with no change. Keyword: text-lint review. *)

#include "share/atspre_staload.hats"

#pub datatype shade = Light | Dark

#pub fn shade_of (s: shade): int

implement shade_of (s) =
  case+ s of
  | Light() => 1
  | Dark() => 2

$UNITTEST.run begin

fn test_dark_is_one (): bool = shade_of(Dark()) = 1

end
