(* review-broken -- a package of text-lint's review tests (bats-lang/repository-prototype#940)
   that does not build: shade_of answers a string where an int is declared. Keyword: text-lint
   review. *)

#include "share/atspre_staload.hats"

#pub datatype shade = Light | Dark

#pub fn shade_of (s: shade): int

implement shade_of (s) =
  case+ s of
  | Light() => 1
  | Dark() => "dark"
