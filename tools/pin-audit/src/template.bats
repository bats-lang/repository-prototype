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
   the values the file has: the first value of each kind (kind 1 @@COMMIT@@, 2 @@COMMENT@@,
   3 @@MINUTE@@) is taken from the file as a range of its bytes, ~1 and ~1 when the template has
   no hole of the kind, the other values of the kind are checked equal to it, and the new
   template is written with them.
   ============================================================ *)

(* The range of the file where the first hole of the kind has its value; the file is the template with its holes filled *)
fun _first {template_loc,file_loc:agz}{template_len,file_len:nat | template_len <= 524288; file_len <= 524288}{template_at:nat | template_at <= template_len}{file_at:nat | file_at <= file_len} .<template_len - template_at>.
  (template_text: !$A.borrow(byte, template_loc, 524288), template_len: int template_len, template_at: int template_at,
   file_text: !$A.borrow(byte, file_loc, 524288), file_len: int file_len, file_at: int file_at, kind: int)
  : [s,e:int | (s < 0 && e < 0) || (0 <= s && s <= e && e <= file_len)] @(int s, int e) =
  if template_at >= template_len then @(~1, ~1)
  else let
    val commit = lit_step(template_text, template_len, template_at, "@@COMMIT@@")
  in
    if commit >= 0 then let
      val hex_end = hex_step(file_text, file_len, file_at, 40)
    in
      if hex_end >= 0 then
        (if kind = 1 then @(file_at, hex_end)
         else _first(template_text, template_len, commit, file_text, file_len, hex_end, kind))
      else @(~1, ~1)
    end
    else let
      val comment = lit_step(template_text, template_len, template_at, "@@COMMENT@@")
    in
      if comment >= 0 then let
        val comment_end = class_end(file_text, file_len, file_at, Class_printable())
      in
        if comment_end > file_at then
          (if kind = 2 then @(file_at, comment_end)
           else _first(template_text, template_len, comment, file_text, file_len, comment_end, kind))
        else @(~1, ~1)
      end
      else let
        val minute = lit_step(template_text, template_len, template_at, "@@MINUTE@@")
      in
        if minute >= 0 then let
          val digit_count = digits_upto_two(file_text, file_len, file_at)
        in
          if digit_count >= 1 then
            (if kind = 3 then @(file_at, file_at + digit_count)
             else _first(template_text, template_len, minute, file_text, file_len, file_at + digit_count, kind))
          else @(~1, ~1)
        end
        else if file_at >= file_len then @(~1, ~1)
        else if byte2int0($A.read<byte>(template_text, template_at)) = byte2int0($A.read<byte>(file_text, file_at)) then
          _first(template_text, template_len, template_at + 1, file_text, file_len, file_at + 1, kind)
        else @(~1, ~1)
      end
    end
  end

(* The first value of the kind (1 commit, 2 comment, 3 minute) of the file that is the template with its holes filled:
   its range of the file, or ~1 and ~1 when the template has no hole of the kind *)
#pub fn template_first {template_loc,file_loc:agz}{template_len,file_len:nat | template_len <= 524288; file_len <= 524288}
  (template_text: !$A.borrow(byte, template_loc, 524288), template_len: int template_len,
   file_text: !$A.borrow(byte, file_loc, 524288), file_len: int file_len, kind: int)
  : [s,e:int | (s < 0 && e < 0) || (0 <= s && s <= e && e <= file_len)] @(int s, int e)

implement template_first (template_text, template_len, file_text, file_len, kind) =
  _first(template_text, template_len, 0, file_text, file_len, 0, kind)

(* Whether the file[a, b) is the same bytes as the range s..e of the file; a kind without a hole (s < 0) has nothing to equal *)
fn _same_range {file_loc:agz}{file_len:nat | file_len <= 524288}{a,b:nat | a <= b; b <= file_len}{s,e:int | s < 0 || (0 <= s && s <= e && e <= file_len)}
  (file_text: !$A.borrow(byte, file_loc, 524288), file_len: int file_len, a: int a, b: int b, s: int s, e: int e): bool =
  if s < 0 then true
  else if e - s = b - a then range_eq_in(file_text, a, b, s)
  else false

(* Every hole of the template has, in the file, the value of its kind that is given as a range *)
fun _same {template_loc,file_loc:agz}{template_len,file_len:nat | template_len <= 524288; file_len <= 524288}{template_at:nat | template_at <= template_len}{file_at:nat | file_at <= file_len}
  {cs,ce,ms,me,ns,ne:int | (cs < 0 || (0 <= cs && cs <= ce && ce <= file_len)) && (ms < 0 || (0 <= ms && ms <= me && me <= file_len)) && (ns < 0 || (0 <= ns && ns <= ne && ne <= file_len))} .<template_len - template_at>.
  (template_text: !$A.borrow(byte, template_loc, 524288), template_len: int template_len, template_at: int template_at,
   file_text: !$A.borrow(byte, file_loc, 524288), file_len: int file_len, file_at: int file_at,
   cs: int cs, ce: int ce, ms: int ms, me: int me, ns: int ns, ne: int ne): bool =
  if template_at >= template_len then true
  else let
    val commit = lit_step(template_text, template_len, template_at, "@@COMMIT@@")
  in
    if commit >= 0 then let
      val hex_end = hex_step(file_text, file_len, file_at, 40)
    in
      if hex_end >= 0 then
        (if _same_range(file_text, file_len, file_at, hex_end, cs, ce) then _same(template_text, template_len, commit, file_text, file_len, hex_end, cs, ce, ms, me, ns, ne)
         else false)
      else false
    end
    else let
      val comment = lit_step(template_text, template_len, template_at, "@@COMMENT@@")
    in
      if comment >= 0 then let
        val comment_end = class_end(file_text, file_len, file_at, Class_printable())
      in
        if comment_end > file_at then
          (if _same_range(file_text, file_len, file_at, comment_end, ms, me) then _same(template_text, template_len, comment, file_text, file_len, comment_end, cs, ce, ms, me, ns, ne)
           else false)
        else false
      end
      else let
        val minute = lit_step(template_text, template_len, template_at, "@@MINUTE@@")
      in
        if minute >= 0 then let
          val digit_count = digits_upto_two(file_text, file_len, file_at)
        in
          if digit_count >= 1 then
            (if _same_range(file_text, file_len, file_at, file_at + digit_count, ns, ne) then _same(template_text, template_len, minute, file_text, file_len, file_at + digit_count, cs, ce, ms, me, ns, ne)
             else false)
          else false
        end
        else if file_at >= file_len then false
        else if byte2int0($A.read<byte>(template_text, template_at)) = byte2int0($A.read<byte>(file_text, file_at)) then
          _same(template_text, template_len, template_at + 1, file_text, file_len, file_at + 1, cs, ce, ms, me, ns, ne)
        else false
      end
    end
  end

(* Whether every hole of the template, filled in the file, has the value its kind has first (a commit twice, the same commit) *)
#pub fn template_same {template_loc,file_loc:agz}{template_len,file_len:nat | template_len <= 524288; file_len <= 524288}
  {cs,ce,ms,me,ns,ne:int | (cs < 0 || (0 <= cs && cs <= ce && ce <= file_len)) && (ms < 0 || (0 <= ms && ms <= me && me <= file_len)) && (ns < 0 || (0 <= ns && ns <= ne && ne <= file_len))}
  (template_text: !$A.borrow(byte, template_loc, 524288), template_len: int template_len,
   file_text: !$A.borrow(byte, file_loc, 524288), file_len: int file_len,
   cs: int cs, ce: int ce, ms: int ms, me: int me, ns: int ns, ne: int ne): bool

implement template_same (template_text, template_len, file_text, file_len, cs, ce, ms, me, ns, ne) =
  _same(template_text, template_len, 0, file_text, file_len, 0, cs, ce, ms, me, ns, ne)

(* The template with each hole filled by the range of the file that is its kind's value: false when the template has a hole
   of a kind that has none (what was written is then not to be used) *)
fun _fill {template_loc,file_loc:agz}{template_len,file_len:nat | template_len <= 524288; file_len <= 524288}{template_at:nat | template_at <= template_len}
  {cs,ce,ms,me,ns,ne:int | (cs < 0 || (0 <= cs && cs <= ce && ce <= file_len)) && (ms < 0 || (0 <= ms && ms <= me && me <= file_len)) && (ns < 0 || (0 <= ns && ns <= ne && ne <= file_len))} .<template_len - template_at>.
  (template_text: !$A.borrow(byte, template_loc, 524288), template_len: int template_len, template_at: int template_at,
   file_text: !$A.borrow(byte, file_loc, 524288), file_len: int file_len, cs: int cs, ce: int ce, ms: int ms, me: int me, ns: int ns, ne: int ne,
   out: !$B.sized_rope): bool =
  if template_at >= template_len then true
  else let
    val commit = lit_step(template_text, template_len, template_at, "@@COMMIT@@")
  in
    if commit >= 0 then
      (if cs >= 0 then let
         val () = $B.sized_rope_copy(out, file_text, cs, ce)
       in _fill(template_text, template_len, commit, file_text, file_len, cs, ce, ms, me, ns, ne, out) end
       else false)
    else let
      val comment = lit_step(template_text, template_len, template_at, "@@COMMENT@@")
    in
      if comment >= 0 then
        (if ms >= 0 then let
           val () = $B.sized_rope_copy(out, file_text, ms, me)
         in _fill(template_text, template_len, comment, file_text, file_len, cs, ce, ms, me, ns, ne, out) end
         else false)
      else let
        val minute = lit_step(template_text, template_len, template_at, "@@MINUTE@@")
      in
        if minute >= 0 then
          (if ns >= 0 then let
             val () = $B.sized_rope_copy(out, file_text, ns, ne)
           in _fill(template_text, template_len, minute, file_text, file_len, cs, ce, ms, me, ns, ne, out) end
           else false)
        else let
          val () = $B.sized_rope_put(out, $AR.low_byte(byte2int0($A.read<byte>(template_text, template_at))))
        in _fill(template_text, template_len, template_at + 1, file_text, file_len, cs, ce, ms, me, ns, ne, out) end
      end
    end
  end

(* The template with its holes filled by the ranges of the file text, written to out *)
#pub fn template_fill {template_loc,file_loc:agz}{template_len,file_len:nat | template_len <= 524288; file_len <= 524288}
  {cs,ce,ms,me,ns,ne:int | (cs < 0 || (0 <= cs && cs <= ce && ce <= file_len)) && (ms < 0 || (0 <= ms && ms <= me && me <= file_len)) && (ns < 0 || (0 <= ns && ns <= ne && ne <= file_len))}
  (template_text: !$A.borrow(byte, template_loc, 524288), template_len: int template_len,
   file_text: !$A.borrow(byte, file_loc, 524288), file_len: int file_len,
   cs: int cs, ce: int ce, ms: int ms, me: int me, ns: int ns, ne: int ne, out: !$B.sized_rope): bool

implement template_fill (template_text, template_len, file_text, file_len, cs, ce, ms, me, ns, ne, out) =
  _fill(template_text, template_len, 0, file_text, file_len, cs, ce, ms, me, ns, ne, out)
