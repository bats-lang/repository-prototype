(* pins -- a file with its commit-pinned `uses:` lines blanked, the bytes the allowlist's hashes are of
   (bats-lang/repository-prototype#1284). Keyword: pin-audit blanked pins.

   A relock moves the commit and the comment of a pinned line and nothing else, so a listed file is hashed
   with every pin written as one: the line

     [spaces][- ]uses: <name>@<40 lowercase hexadecimal digits>[ # <comment>]

   has 40 zeros for its commit and one 0 for its comment. The result is a file with pins of the same form, so
   a file is blanked to the same bytes as another only when the two differ in pins alone. Whether the pins are
   right is for `bats check-pins`. A line that is not wholly of this form (a tag, a shorter commit, a comment
   with a character of a shell: the line may stand in a script) is kept and so compared. Nothing here reads YAML. *)

#include "share/atspre_staload.hats"

#use array as A
#use builder as B

staload "support.sats"

(* What a line is: no pin, a pin with no comment or a pin with one. commit_start is where the 40 digits are. Every
   caller matches all three (case+). *)
datavtype pin_line (line_start: int, line_stop: int) =
  | Pin_none (line_start, line_stop)
  | {commit_start:nat | line_start <= commit_start; commit_start + 40 == line_stop}
    Pin_bare (line_start, line_stop) of (int commit_start)
  | {commit_start:nat | line_start <= commit_start; commit_start + 44 <= line_stop}
    Pin_commented (line_start, line_stop) of (int commit_start)

fun _after_spaces {l:agz}{line_stop:nat | line_stop <= 524288}{at:nat | at <= line_stop} .<line_stop - at>.
  (text: !$A.borrow(byte, l, 524288), line_stop: int line_stop, at: int at): [after:nat | at <= after; after <= line_stop] int after =
  if at >= line_stop then at
  else if byte2int0($A.read<byte>(text, at)) = 32 then _after_spaces(text, line_stop, at + 1)
  else at

(* The line text[line_start, line_stop) *)
fn _pin_line {l:agz}{line_stop:nat | line_stop <= 524288}{line_start:nat | line_start <= line_stop}
  (text: !$A.borrow(byte, l, 524288), line_start: int line_start, line_stop: int line_stop): pin_line(line_start, line_stop) = let
  val indented = _after_spaces(text, line_stop, line_start)
  val dashed = lit_step(text, line_stop, indented, "- ")
  val key_start = (if dashed >= 0 then dashed else indented): [k:nat | line_start <= k; k <= line_stop] int k
  val name_start = lit_step(text, line_stop, key_start, "uses: ")
in
  if name_start < 0 then Pin_none()
  else let
    val name_stop = class_end(text, line_stop, name_start, Class_path())
    val commit_start = lit_step(text, line_stop, name_stop, "@")
  in
    if name_stop <= name_start then Pin_none()
    else if commit_start < 0 then Pin_none()
    else let
      val commit_stop = hex_step(text, line_stop, commit_start, 40)
    in
      if commit_stop < 0 then Pin_none()
      else if commit_stop = line_stop then Pin_bare(commit_start)
      else let
        val comment_start = lit_step(text, line_stop, commit_stop, " # ")
      in
        if comment_start < 0 then Pin_none()
        else if comment_start >= line_stop then Pin_none()
        else if class_end(text, line_stop, comment_start, Class_pin_comment()) < line_stop then Pin_none()
        else Pin_commented(commit_start)
      end
    end
  end
end

(* The line text[line_start, line_stop), blanked, appended to out: never longer than the line *)
fn _blank_line {l:agz}{line_stop:nat | line_stop <= 524288}{line_start:nat | line_start <= line_stop}{m:nat | m <= line_start}
  (text: !$A.borrow(byte, l, 524288), line_start: int line_start, line_stop: int line_stop,
   out: !$B.builder(m) >> [k:nat | k <= line_stop] $B.builder(k)): void =
  case+ _pin_line(text, line_start, line_stop) of
  | ~Pin_none() => put_range(text, line_start, line_stop, out)
  | ~Pin_bare(commit_start) => let
      val () = put_range(text, line_start, commit_start, out)
    in $B.bput(out, "0000000000000000000000000000000000000000") end
  | ~Pin_commented(commit_start) => let
      val () = put_range(text, line_start, commit_start, out)
    in $B.bput(out, "0000000000000000000000000000000000000000 # 0") end

(* The lines of text[0, text_len) from line_start, blanked, appended to out: never longer than the lines *)
fun _blank_lines {l:agz}{text_len:nat | text_len <= 524288}{line_start:nat | line_start <= text_len}{m:nat | m <= line_start} .<text_len - line_start>.
  (text: !$A.borrow(byte, l, 524288), text_len: int text_len, line_start: int line_start,
   out: !$B.builder(m) >> [k:nat | k <= text_len] $B.builder(k)): void = let
  val line_stop = line_end(text, text_len, line_start)
  val () = _blank_line(text, line_start, line_stop, out)
in
  if line_stop >= text_len then ()
  else let
    val () = $B.bput(out, "\n")
  in _blank_lines(text, text_len, line_stop + 1, out) end
end

(* text[0, text_len) with the commit and the comment of each pinned `uses:` line blanked (see the head), and its length *)
#pub fn pins_blanked {l:agz}{text_len:nat | text_len <= 524288}
  (text: !$A.borrow(byte, l, 524288), text_len: int text_len): [out_loc:agz][blanked_len:nat | blanked_len <= text_len] @($A.arr(byte, out_loc, 524288), int blanked_len)

implement pins_blanked (text, text_len) = let
  var out : $B.builder(0) = $B.create()
  val () = _blank_lines(text, text_len, 0, out)
  val @(blanked, blanked_len) = $B.to_arr(out)
in @(blanked, blanked_len) end
