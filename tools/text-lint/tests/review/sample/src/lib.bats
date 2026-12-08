(* review-sample -- the package that text-lint's review tests check (bats-lang/repository-prototype#940):
   a match of three colors whose tests need the red and green arms and not the blue ones, a match
   with a default arm, a match that opens with case, and a printer copied for standard error.
   Keyword: text-lint review. *)

#include "share/atspre_staload.hats"

#pub datatype color = Red | Green | Blue

#pub fn color_name (c: color): string

implement color_name (c) =
  case+ c of
  | Red() => "red"
  | Green() => "green"
  | Blue() => "blue"

#pub fn is_red (c: color): bool

implement is_red (c) =
  case+ c of
  | Red() => true
  | Green() => false
  | Blue() => false

#pub fn is_green (c: color): bool

implement is_green (c) =
  case+ c of
  | Green() => true
  | _ => false

#pub fn is_blue (c: color): bool

implement is_blue (c) =
  case c of
  | Blue() => true
  | Red() => false
  | Green() => false

#pub fn print_color (c: color): void

implement print_color (c) = let
  val () = print_string("the color: ")
  val () = print_string(color_name(c))
  val () = print_string(", named")
  val () = print_newline()
in () end

#pub fn prerr_color (c: color): void

implement prerr_color (c) = let
  val () = prerr_string("the color: ")
  val () = prerr_string(color_name(c))
  val () = prerr_string(", named")
  val () = prerr_newline()
in () end

$UNITTEST.run begin

fn test_red_and_green_are_named (): bool =
  color_name(Red()) = "red" && color_name(Green()) = "green"

fn test_red_is_red (): bool =
  is_red(Red()) && is_green(Green())

end
