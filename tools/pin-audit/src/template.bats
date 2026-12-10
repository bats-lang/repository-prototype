(* template -- a file equal to a template with its holes filled
   (bats-lang/repository-prototype#396). Keyword: pin-audit template.

   The template is split at its markers and each segment is compared with
   the file byte for byte; a hole's value is checked against its class:
   @@COMMIT@@ is exactly 40 lowercase hexadecimal digits, @@COMMENT@@ is a
   run of one or more printable ASCII characters (space to `~`, so it ends
   at the end of the line), @@MINUTE@@ is one or two decimal digits. Any
   other text is a segment. The file must end where the template ends.
   Nothing here reads YAML. *)

#include "share/atspre_staload.hats"

#use array as A
#use arith as AR
#use builder as B

staload "support.sats"

fun _walk {template_loc,file_loc:agz}{template_len,file_len:nat | template_len <= 524288; file_len <= 524288}{template_at:nat | template_at <= template_len}{file_at:nat | file_at <= file_len} .<template_len - template_at>.
  (template_text: !$A.borrow(byte, template_loc, 524288), template_len: int template_len, template_at: int template_at,
   file_text: !$A.borrow(byte, file_loc, 524288), file_len: int file_len, file_at: int file_at): bool =
  if template_at >= template_len then file_at >= file_len
  else let
    val commit = lit_step(template_text, template_len, template_at, "@@COMMIT@@")
  in
    if commit >= 0 then let
      val hex_end = hex_step(file_text, file_len, file_at, 40)
    in if hex_end >= 0 then _walk(template_text, template_len, commit, file_text, file_len, hex_end) else false end
    else let
      val comment = lit_step(template_text, template_len, template_at, "@@COMMENT@@")
    in
      if comment >= 0 then let
        val comment_end = class_end(file_text, file_len, file_at, Class_printable())
      in if comment_end > file_at then _walk(template_text, template_len, comment, file_text, file_len, comment_end) else false end
      else let
        val minute = lit_step(template_text, template_len, template_at, "@@MINUTE@@")
      in
        if minute >= 0 then let
          val digit_count = digits_upto_two(file_text, file_len, file_at)
        in if digit_count >= 1 then _walk(template_text, template_len, minute, file_text, file_len, file_at + digit_count) else false end
        else if file_at >= file_len then false
        else if byte2int0($A.read<byte>(template_text, template_at)) = byte2int0($A.read<byte>(file_text, file_at)) then _walk(template_text, template_len, template_at + 1, file_text, file_len, file_at + 1)
        else false
      end
    end
  end

(* Whether the file file_text[0, file_len) is the template template_text[0, template_len) with its holes filled *)
#pub fn template_matches {template_loc,file_loc:agz}{template_len,file_len:nat | template_len <= 524288; file_len <= 524288}
  (template_text: !$A.borrow(byte, template_loc, 524288), template_len: int template_len,
   file_text: !$A.borrow(byte, file_loc, 524288), file_len: int file_len): bool

implement template_matches (template_text, template_len, file_text, file_len) = _walk(template_text, template_len, 0, file_text, file_len, 0)


(* ============================================================
   The values of the holes (bats-lang/repository-prototype#899, keyword: pin-audit refresh)

   A file that is a template with its holes filled has a value for each hole. The relock
   brings a file that equals an old form of a template to the template that replaced it, with
   the values the file has, by order: the nth hole of the new template (kind 1 @@COMMIT@@,
   2 @@COMMENT@@, 3 @@MINUTE@@) takes the value of the nth hole of the old form, as a range of
   the file's bytes. The two forms must have the same kinds in the same order, or nothing is
   written. A form whose holes have different values (pwa's check.yml has several commits,
   each of its own action) is brought over as it is: no hole is made equal to another.
   ============================================================ *)

(* The range of the file where the nth hole (from 0) has its value; the file is the template with its holes filled *)
fun _nth {template_loc,file_loc:agz}{template_len,file_len:nat | template_len <= 524288; file_len <= 524288}{template_at:nat | template_at <= template_len}{file_at:nat | file_at <= file_len} .<template_len - template_at>.
  (template_text: !$A.borrow(byte, template_loc, 524288), template_len: int template_len, template_at: int template_at,
   file_text: !$A.borrow(byte, file_loc, 524288), file_len: int file_len, file_at: int file_at, n: int)
  : [s,e:int | (s < 0 && e < 0) || (0 <= s && s <= e && e <= file_len)] @(int s, int e) =
  if template_at >= template_len then @(~1, ~1)
  else let
    val commit = lit_step(template_text, template_len, template_at, "@@COMMIT@@")
  in
    if commit >= 0 then let
      val hex_end = hex_step(file_text, file_len, file_at, 40)
    in
      if hex_end >= 0 then
        (if n = 0 then @(file_at, hex_end)
         else _nth(template_text, template_len, commit, file_text, file_len, hex_end, n - 1))
      else @(~1, ~1)
    end
    else let
      val comment = lit_step(template_text, template_len, template_at, "@@COMMENT@@")
    in
      if comment >= 0 then let
        val comment_end = class_end(file_text, file_len, file_at, Class_printable())
      in
        if comment_end > file_at then
          (if n = 0 then @(file_at, comment_end)
           else _nth(template_text, template_len, comment, file_text, file_len, comment_end, n - 1))
        else @(~1, ~1)
      end
      else let
        val minute = lit_step(template_text, template_len, template_at, "@@MINUTE@@")
      in
        if minute >= 0 then let
          val digit_count = digits_upto_two(file_text, file_len, file_at)
        in
          if digit_count >= 1 then
            (if n = 0 then @(file_at, file_at + digit_count)
             else _nth(template_text, template_len, minute, file_text, file_len, file_at + digit_count, n - 1))
          else @(~1, ~1)
        end
        else if file_at >= file_len then @(~1, ~1)
        else if byte2int0($A.read<byte>(template_text, template_at)) = byte2int0($A.read<byte>(file_text, file_at)) then
          _nth(template_text, template_len, template_at + 1, file_text, file_len, file_at + 1, n)
        else @(~1, ~1)
      end
    end
  end

(* The value (a range of the file) of the nth hole, from 0, of the file that is the template with its holes filled:
   ~1 and ~1 when the template has no nth hole *)
#pub fn template_nth {template_loc,file_loc:agz}{template_len,file_len:nat | template_len <= 524288; file_len <= 524288}
  (template_text: !$A.borrow(byte, template_loc, 524288), template_len: int template_len,
   file_text: !$A.borrow(byte, file_loc, 524288), file_len: int file_len, n: int)
  : [s,e:int | (s < 0 && e < 0) || (0 <= s && s <= e && e <= file_len)] @(int s, int e)

implement template_nth (template_text, template_len, file_text, file_len, n) =
  _nth(template_text, template_len, 0, file_text, file_len, 0, n)

(* The kind of the nth hole of the template (1 commit, 2 comment, 3 minute), 0 when it has no nth hole *)
fun _kind_nth {template_loc:agz}{template_len:nat | template_len <= 524288}{template_at:nat | template_at <= template_len} .<template_len - template_at>.
  (template_text: !$A.borrow(byte, template_loc, 524288), template_len: int template_len, template_at: int template_at, n: int): int =
  if template_at >= template_len then 0
  else let
    val commit = lit_step(template_text, template_len, template_at, "@@COMMIT@@")
  in
    if commit >= 0 then (if n = 0 then 1 else _kind_nth(template_text, template_len, commit, n - 1))
    else let
      val comment = lit_step(template_text, template_len, template_at, "@@COMMENT@@")
    in
      if comment >= 0 then (if n = 0 then 2 else _kind_nth(template_text, template_len, comment, n - 1))
      else let
        val minute = lit_step(template_text, template_len, template_at, "@@MINUTE@@")
      in
        if minute >= 0 then (if n = 0 then 3 else _kind_nth(template_text, template_len, minute, n - 1))
        else _kind_nth(template_text, template_len, template_at + 1, n)
      end
    end
  end

(* The new template written to out with the nth hole of it filled by the nth hole of the file that is the old form filled, from
   hole k: false when a hole has a different kind in the old form, or the old form has more holes than the new one *)
fun _fill_order {new_loc,old_loc,file_loc:agz}{new_len,old_len,file_len:nat | new_len <= 524288; old_len <= 524288; file_len <= 524288}{new_at:nat | new_at <= new_len} .<new_len - new_at>.
  (new_text: !$A.borrow(byte, new_loc, 524288), new_len: int new_len, new_at: int new_at,
   old_text: !$A.borrow(byte, old_loc, 524288), old_len: int old_len,
   file_text: !$A.borrow(byte, file_loc, 524288), file_len: int file_len, k: int, out: !$B.sized_rope): bool =
  if new_at >= new_len then (_kind_nth(old_text, old_len, 0, k) = 0)
  else let
    val commit = lit_step(new_text, new_len, new_at, "@@COMMIT@@")
  in
    if commit >= 0 then let
      val @(s, e) = _nth(old_text, old_len, 0, file_text, file_len, 0, k)
    in
      if s < 0 then false
      else if _kind_nth(old_text, old_len, 0, k) = 1 then let
        val () = $B.sized_rope_copy(out, file_text, s, e)
      in _fill_order(new_text, new_len, commit, old_text, old_len, file_text, file_len, k + 1, out) end
      else false
    end
    else let
      val comment = lit_step(new_text, new_len, new_at, "@@COMMENT@@")
    in
      if comment >= 0 then let
        val @(s, e) = _nth(old_text, old_len, 0, file_text, file_len, 0, k)
      in
        if s < 0 then false
        else if _kind_nth(old_text, old_len, 0, k) = 2 then let
          val () = $B.sized_rope_copy(out, file_text, s, e)
        in _fill_order(new_text, new_len, comment, old_text, old_len, file_text, file_len, k + 1, out) end
        else false
      end
      else let
        val minute = lit_step(new_text, new_len, new_at, "@@MINUTE@@")
      in
        if minute >= 0 then let
          val @(s, e) = _nth(old_text, old_len, 0, file_text, file_len, 0, k)
        in
          if s < 0 then false
          else if _kind_nth(old_text, old_len, 0, k) = 3 then let
            val () = $B.sized_rope_copy(out, file_text, s, e)
          in _fill_order(new_text, new_len, minute, old_text, old_len, file_text, file_len, k + 1, out) end
          else false
        end
        else let
          val () = $B.sized_rope_put(out, $AR.low_byte(byte2int0($A.read<byte>(new_text, new_at))))
        in _fill_order(new_text, new_len, new_at + 1, old_text, old_len, file_text, file_len, k, out) end
      end
    end
  end

(* The new template with its holes filled by the holes of the file that is the old form filled, by order (see the head of this section) *)
#pub fn template_fill_by_order {new_loc,old_loc,file_loc:agz}{new_len,old_len,file_len:nat | new_len <= 524288; old_len <= 524288; file_len <= 524288}
  (new_text: !$A.borrow(byte, new_loc, 524288), new_len: int new_len,
   old_text: !$A.borrow(byte, old_loc, 524288), old_len: int old_len,
   file_text: !$A.borrow(byte, file_loc, 524288), file_len: int file_len, out: !$B.sized_rope): bool

implement template_fill_by_order (new_text, new_len, old_text, old_len, file_text, file_len, out) =
  _fill_order(new_text, new_len, 0, old_text, old_len, file_text, file_len, 0, out)
