(* review-fixtures -- a package of text-lint's review tests (bats-lang/repository-prototype#1042)
   whose tests/static holds bats fixtures and no run.sh, and whose arm of Light only a reject fixture
   needs: the fixture's snippet, put before shade_of's implement, declares an exit_void of a string,
   so the arm replaced by a stop (exit_void(97)) is an error of shade_of too, which the fixture's
   expect does not allow. No unit test reaches the arm. Keyword: text-lint review. *)

#include "share/atspre_staload.hats"

#pub datatype shade = Light | Dark

#pub fn shade_of (s: shade): int

implement shade_of (s) =
  case+ s of
  | Light() => 1
  | Dark() => 2
