(* review-waiting -- a package of text-lint's review tests (bats-lang/repository-prototype#949):
   with the arm of shade_name changed, test_shade_name_is_light fails and test_light_is_labeled
   waits an hour; with the arm of shade_label changed, only test_light_is_labeled waits. Keyword: text-lint review. *)

#include "share/atspre_staload.hats"

#use process as P

#pub datatype shade = Light | Dark

#pub fn shade_name (s: shade): string

implement shade_name (s) =
  case+ s of
  | Light() => "light"
  | Dark() => "dark"

#pub fn shade_label (s: shade): string

implement shade_label (s) =
  case+ s of
  | Light() => "light"
  | Dark() => "dark"

fn _waited (): bool =
  case+ $P.clock_wait(3600, 0) of
  | ~$P.clock_waited() => true
  | ~$P.clock_wait_failed(_) => false

fn _labeled (s: shade): bool =
  if shade_name(s) = "light" then (if shade_label(s) = "light" then true else _waited())
  else _waited()

$UNITTEST.run begin

fn test_shade_name_is_light (): bool = shade_name(Light()) = "light"

fn test_light_is_labeled (): bool = _labeled(Light())

end
