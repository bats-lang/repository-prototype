(* source -- the tokens, the matches and the definitions of a bats source file, for the review
   checks (bats-lang/repository-prototype#940). Keyword: text-lint review.

   A token is a span of the text, and what it is, is its first byte: a name (a letter, _, $ or #
   first; letters, digits, _, ' and dots after it: $A.read, #pub; case+ and val- are one name), a
   number (a digit first), a string literal (a double quote first), a char literal ('x' or '\x'),
   or a symbol (=>, ||, an opener @( '( and the like, else one byte). Blanks, (* comments *)
   (nested) and // line comments are between tokens. Nesting is counted by the openers (, [, {,
   @(, @[, @{, '(, '[, '{, let, begin and local) and the closers ), ], } and end.

   A match of constructors is one with an arm whose pattern is a constructor application: a name
   (qualified as $R.ok or not, after a ~ or not) followed by (.

   The arms of a match, for the mutants of review.bats: after the "of" of a case (case, case+ or
   case-), each arm is a pattern up to its => and a body up to the next | of the match, as ATS
   reads them: a nested case without brackets takes every arm after it. A match ends at a closer
   of its own level, at a , or ; of its level, at a then or an else of its level that no if of its
   bodies opened, and at a name that starts a declaration (val, var, prval, in, and, where, fn,
   fun, implement and the rest of _ends_match). A match in a $UNITTEST.run block or in a proof
   (prfn, prfun, primplement, praxi, prval) is a test's or a proof's, which the mutants leave alone.

   A definition is a fn, a fun or an implement at the top level, up to the next name that starts a
   declaration there. *)

#include "share/atspre_staload.hats"

#use array as A

staload "support.sats"

fn _byte {l:agz}{n:pos}{i:nat | i < n} (text: !$A.borrow(byte, l, n), i: int i): int =
  byte2int0($A.read<byte>(text, i))

fn _is_letter (c: int): bool = (c >= 65 && c <= 90) || (c >= 97 && c <= 122)

fn _is_digit (c: int): bool = c >= 48 && c <= 57

(* a letter, a digit, _, ' or a dot: a byte of a name after its first *)
fn _is_name_byte (c: int): bool = _is_letter(c) || _is_digit(c) || c = 95 || c = 39 || c = 46

fn _is_blank (c: int): bool = c = 32 || c = 9 || c = 10 || c = 13

(* Whether text[i, i + 2) of text[0, len) are the bytes first and second *)
fn _pair_at {l:agz}{n:pos}{len:nat | len <= n}{i:nat}
  (text: !$A.borrow(byte, l, n), len: int len, i: int i, first: int, second: int)
  : [at:bool | ~at || i + 2 <= len] bool at =
  if i + 1 >= len then false
  else if _byte(text, i) <> first then false
  else if _byte(text, i + 1) <> second then false
  else true

(* The end of the comment whose depth is depth after text[i]: after its last close *)
fun _comment_stop {l:agz}{n:pos}{len:nat | len <= n}{i:nat | i <= len} .<len - i>.
  (text: !$A.borrow(byte, l, n), len: int len, i: int i, depth: int): [j:nat | i <= j; j <= len] int j =
  if i >= len then len
  else if _pair_at(text, len, i, 40, 42) then _comment_stop(text, len, i + 2, depth + 1)
  else if _pair_at(text, len, i, 42, 41) then
    (if depth <= 1 then i + 2 else _comment_stop(text, len, i + 2, depth - 1))
  else _comment_stop(text, len, i + 1, depth)

(* The first place at or after i that is not a blank or a comment *)
fun _blank_stop {l:agz}{n:pos}{len:nat | len <= n}{i:nat | i <= len} .<len - i>.
  (text: !$A.borrow(byte, l, n), len: int len, i: int i): [j:nat | i <= j; j <= len] int j =
  if i >= len then len
  else if _is_blank(_byte(text, i)) then _blank_stop(text, len, i + 1)
  else if _pair_at(text, len, i, 40, 42) then _blank_stop(text, len, _comment_stop(text, len, i + 2, 1))
  else if _pair_at(text, len, i, 47, 47) then
    _blank_stop(text, len, find_byte(text, len, i + 2, 10))
  else i

fun _name_stop {l:agz}{n:pos}{len:nat | len <= n}{i:nat | i <= len} .<len - i>.
  (text: !$A.borrow(byte, l, n), len: int len, i: int i): [j:nat | i <= j; j <= len] int j =
  if i >= len then len
  else if _is_name_byte(_byte(text, i)) then _name_stop(text, len, i + 1)
  else i

(* After the opening quote at i - 1: the place after the closing quote, else len *)
fun _string_stop {l:agz}{n:pos}{len:nat | len <= n}{i:nat | i <= len} .<len - i>.
  (text: !$A.borrow(byte, l, n), len: int len, i: int i): [j:nat | i <= j; j <= len] int j =
  if i >= len then len
  else if _byte(text, i) = 34 then i + 1
  else if _byte(text, i) = 92 then (if i + 2 <= len then _string_stop(text, len, i + 2) else len)
  else _string_stop(text, len, i + 1)

(* case+, case-, val+ and val- are one name *)
fn _signed_stop {l:agz}{n:pos}{len:nat | len <= n}{start,stop:nat | start <= stop; stop <= len}
  (text: !$A.borrow(byte, l, n), len: int len, start: int start, stop: int stop)
  : [j:nat | stop <= j; j <= len] int j =
  if stop >= len then stop
  else if ~(span_is(text, start, stop, "case") || span_is(text, start, stop, "val")) then stop
  else if _byte(text, stop) = 43 || _byte(text, stop) = 45 then stop + 1
  else stop

(* A symbol at start < len: =>, ||, an opener of two bytes, else one byte *)
fn _symbol_stop {l:agz}{n:pos}{len:nat | len <= n}{start:nat | start < len}
  (text: !$A.borrow(byte, l, n), len: int len, start: int start): [j:nat | start < j; j <= len] int j =
  if start + 1 >= len then start + 1
  else let
    val first = _byte(text, start)
    val second = _byte(text, start + 1)
  in
    if (first = 61 && second = 62) || (first = 124 && second = 124) then start + 2
    else if (first = 64 || first = 39) && (second = 40 || second = 91 || second = 123) then start + 2
    else start + 1
  end

(* The stop of the token that starts with a quote at start < len: a char literal ('x' or '\x'),
   else a symbol *)
fn _quoted_stop {l:agz}{n:pos}{len:nat | len <= n}{start:nat | start < len}
  (text: !$A.borrow(byte, l, n), len: int len, start: int start): [j:nat | start < j; j <= len] int j =
  if start + 3 >= len then _symbol_stop(text, len, start)
  else if _byte(text, start + 2) = 39 then start + 3
  else if _byte(text, start + 1) = 92 && _byte(text, start + 3) = 39 then start + 4
  else _symbol_stop(text, len, start)

(* The token of text[0, len) that is first at or after i, as text[start, stop): a token that is
   there is not empty; at the end, start and stop are len *)
#pub fn next_token {l:agz}{n:pos}{len:nat | len <= n}{i:nat | i <= len}
  (text: !$A.borrow(byte, l, n), len: int len, i: int i)
  : [start,stop:nat | i <= start; start <= stop; stop <= len; start < stop || stop == len]
    @(int start, int stop)

implement next_token (text, len, i) = let
  val start = _blank_stop(text, len, i)
in
  if start >= len then @(len, len)
  else let
    val first = _byte(text, start)
  in
    if _is_letter(first) || first = 95 || first = 36 || first = 35 then let
      val name_stop = _name_stop(text, len, start + 1)
      val stop = _signed_stop(text, len, start, name_stop)
    in @(start, stop) end
    else if _is_digit(first) then let val stop = _name_stop(text, len, start + 1) in @(start, stop) end
    else if first = 34 then let val stop = _string_stop(text, len, start + 1) in @(start, stop) end
    else if first = 39 then let val stop = _quoted_stop(text, len, start) in @(start, stop) end
    else let val stop = _symbol_stop(text, len, start) in @(start, stop) end
  end
end

(* Whether the token text[start, stop) is a name *)
#pub fn is_name {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (text: !$A.borrow(byte, l, n), start: int start, stop: int stop): bool

implement is_name (text, start, stop) =
  if start >= stop then false
  else let val first = _byte(text, start) in _is_letter(first) || first = 95 || first = 36 || first = 35 end

(* Whether the token text[start, stop) is a string literal *)
#pub fn is_string {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (text: !$A.borrow(byte, l, n), start: int start, stop: int stop): bool

implement is_string (text, start, stop) = if start >= stop then false else _byte(text, start) = 34

(* Whether the token text[start, stop) opens a nesting *)
fn _opens {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (text: !$A.borrow(byte, l, n), start: int start, stop: int stop): bool =
  span_is(text, start, stop, "(") || span_is(text, start, stop, "[")
  || span_is(text, start, stop, "{") || span_is(text, start, stop, "@(")
  || span_is(text, start, stop, "@[") || span_is(text, start, stop, "@{")
  || span_is(text, start, stop, "'(") || span_is(text, start, stop, "'[")
  || span_is(text, start, stop, "'{") || span_is(text, start, stop, "let")
  || span_is(text, start, stop, "begin") || span_is(text, start, stop, "local")

(* Whether the token text[start, stop) closes a nesting *)
fn _closes {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (text: !$A.borrow(byte, l, n), start: int start, stop: int stop): bool =
  span_is(text, start, stop, ")") || span_is(text, start, stop, "]")
  || span_is(text, start, stop, "}") || span_is(text, start, stop, "end")

(* Whether the token text[start, stop) is case, case+ or case- *)
#pub fn is_case {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (text: !$A.borrow(byte, l, n), start: int start, stop: int stop): bool

implement is_case (text, start, stop) =
  span_is(text, start, stop, "case") || span_is(text, start, stop, "case+")
  || span_is(text, start, stop, "case-")

(* A name that starts a declaration at the top level *)
fn _starts_declaration {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (text: !$A.borrow(byte, l, n), start: int start, stop: int stop): bool =
  span_is(text, start, stop, "fn") || span_is(text, start, stop, "fun")
  || span_is(text, start, stop, "implement") || span_is(text, start, stop, "prfn")
  || span_is(text, start, stop, "prfun") || span_is(text, start, stop, "primplement")
  || span_is(text, start, stop, "praxi") || span_is(text, start, stop, "#pub")
  || span_is(text, start, stop, "val") || span_is(text, start, stop, "var")
  || span_is(text, start, stop, "prval") || span_is(text, start, stop, "and")
  || span_is(text, start, stop, "datatype") || span_is(text, start, stop, "datavtype")
  || span_is(text, start, stop, "dataprop") || span_is(text, start, stop, "dataview")
  || span_is(text, start, stop, "typedef") || span_is(text, start, stop, "vtypedef")
  || span_is(text, start, stop, "stadef") || span_is(text, start, stop, "macdef")
  || span_is(text, start, stop, "staload") || span_is(text, start, stop, "#use")
  || span_is(text, start, stop, "#include") || span_is(text, start, stop, "#target")
  || span_is(text, start, stop, "extern") || span_is(text, start, stop, "$UNITTEST.run")
  || span_is(text, start, stop, "abstype") || span_is(text, start, stop, "absvtype")

(* A token that ends a match when it is at the match's level (a closer is counted apart) *)
fn _ends_match {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (text: !$A.borrow(byte, l, n), start: int start, stop: int stop): bool =
  _starts_declaration(text, start, stop) || span_is(text, start, stop, "in")
  || span_is(text, start, stop, "where") || span_is(text, start, stop, "val+")
  || span_is(text, start, stop, "val-") || span_is(text, start, stop, ",")
  || span_is(text, start, stop, ";")

(* Whether the pattern that starts at text[start, len) is a constructor application: a name
   (after a ~ or not) followed by ( *)
#pub fn is_constructor_pattern {l:agz}{n:pos}{len:nat | len <= n}{start:nat | start <= len}
  (text: !$A.borrow(byte, l, n), len: int len, start: int start): bool

(* The first token of text[start, len) that is not ~ *)
fn _past_tilde {l:agz}{n:pos}{len:nat | len <= n}{start:nat | start <= len}
  (text: !$A.borrow(byte, l, n), len: int len, start: int start)
  : [s,e:nat | start <= s; s <= e; e <= len] @(int s, int e) = let
  val @(first_start, first_stop) = next_token(text, len, start)
in
  if span_is(text, first_start, first_stop, "~") then next_token(text, len, first_stop)
  else @(first_start, first_stop)
end

implement is_constructor_pattern (text, len, start) = let
  val @(name_start, name_stop) = _past_tilde(text, len, start)
  val @(after_start, after_stop) = next_token(text, len, name_stop)
in
  is_name(text, name_start, name_stop) && span_is(text, after_start, after_stop, "(")
end

(* After the case token that stops at i: the place after its "of" (at its level), else len *)
fun _of_stop {l:agz}{n:pos}{len:nat | len <= n}{i:nat | i <= len}{depth:nat} .<len - i>.
  (text: !$A.borrow(byte, l, n), len: int len, i: int i, depth: int depth)
  : [j:nat | i <= j; j <= len] int j = let
  val @(start, stop) = next_token(text, len, i)
in
  if stop >= len then len
  else if depth = 0 && span_is(text, start, stop, "of") then stop
  else if _opens(text, start, stop) then _of_stop(text, len, stop, depth + 1)
  else if _closes(text, start, stop) then (if depth > 0 then _of_stop(text, len, stop, depth - 1) else stop)
  else _of_stop(text, len, stop, depth)
end

(* Whether the match whose arms are read from i has, before limit, an arm at its level whose
   pattern is a constructor application, read up to a closer of it or a token that ends it *)
fun _constructor_arm {l:agz}{n:pos}{limit:nat | limit <= n}{i:nat | i <= limit} .<limit - i>.
  (text: !$A.borrow(byte, l, n), limit: int limit, i: int i, depth: int): bool = let
  val @(start, stop) = next_token(text, limit, i)
in
  if stop >= limit then false
  else if depth = 0 && span_is(text, start, stop, "|") then
    (if is_constructor_pattern(text, limit, stop) then true
     else _constructor_arm(text, limit, stop, 0))
  else if _opens(text, start, stop) then _constructor_arm(text, limit, stop, depth + 1)
  else if _closes(text, start, stop) then
    (if depth <= 0 then false else _constructor_arm(text, limit, stop, depth - 1))
  else if depth = 0 && _ends_match(text, start, stop) then false
  else _constructor_arm(text, limit, stop, depth)
end

(* Whether the match of the case token that stops at i has, before limit, an arm whose pattern is
   a constructor application: a match of constructors *)
#pub fn has_constructor_arm {l:agz}{n:pos}{limit:nat | limit <= n}{i:nat | i <= limit}
  (text: !$A.borrow(byte, l, n), limit: int limit, i: int i): bool

implement has_constructor_arm (text, limit, i) = _constructor_arm(text, limit, _of_stop(text, limit, i, 0), 0)

(* The owners of the groups the scan of _owner is in, the innermost first: the start of the last
   case before each group opened, in the nesting it opened in (-1 when there is none), count of
   them *)
datavtype outer_owners(len:int, int) =
  | Outer_none(len, 0)
  | {count:nat}{owner:int | ~1 <= owner; owner <= len}
    Outer_more(len, count + 1) of (int owner, outer_owners(len, count))

fun _free_outer {len:nat}{count:nat} .<count>. (outer: outer_owners(len, count)): void =
  case+ outer of
  | ~Outer_none() => ()
  | ~Outer_more(_, rest) => _free_outer(rest)

(* The case that owns the arm at target, read from i, in the groups outer holds the owners of:
   whether the scan reached target in the nesting it is in, the start of the last case before
   target in that nesting (-1 when there is none, or an ifcase or a declaration came after it),
   and where the scan stopped. A group that opens is held in outer and a tail call reads on, so
   the stack does not grow with the groups (keyword: text-lint tail calls, #1219) *)
fun _owner {l:agz}{n:pos}{len:nat | len <= n}{i:nat | i <= len}{owner:int | ~1 <= owner; owner <= len}
  {count:nat} .<len - i>.
  (text: !$A.borrow(byte, l, n), len: int len, i: int i, target: int, owner: int owner,
   outer: outer_owners(len, count))
  : [j:nat | i <= j; j <= len][found:int | ~1 <= found; found <= len] @(bool, int found, int j) = let
  val @(start, stop) = next_token(text, len, i)
in
  if start >= target then let val () = _free_outer(outer) in @(true, owner, start) end
  else if stop >= len then let val () = _free_outer(outer) in @(false, ~1, len) end
  else if _closes(text, start, stop) then
    (case+ outer of
     | ~Outer_none() => @(false, owner, stop)
     | ~Outer_more(outer_owner, rest) => _owner(text, len, stop, target, outer_owner, rest))
  else if _opens(text, start, stop) then _owner(text, len, stop, target, ~1, Outer_more(owner, outer))
  else if is_case(text, start, stop) then _owner(text, len, stop, target, start, outer)
  else if span_is(text, start, stop, "ifcase") || _starts_declaration(text, start, stop) then
    _owner(text, len, stop, target, ~1, outer)
  else _owner(text, len, stop, target, owner, outer)
end

(* The start of the case whose match has the arm whose | starts at target, else -1 *)
#pub fn owner_of {l:agz}{n:pos}{len:nat | len <= n}
  (text: !$A.borrow(byte, l, n), len: int len, target: int): [owner:int | ~1 <= owner; owner <= len] int owner

implement owner_of (text, len, target) = let
  val @(_, owner, _) = _owner(text, len, 0, target, ~1, Outer_none())
in owner end

(* The arms of the matches of a file of len bytes, count of them: for each, the pattern
   text[pattern_start, pattern_stop) before its =>, the body text[body_start, body_stop) after it,
   whether its match is a test's or a proof's, and whether its match is one of constructors *)
#pub datavtype arms(len:int, int) =
  | Arms_end(len, 0)
  | {count:nat}{pattern_start,pattern_stop,body_start,body_stop:nat | pattern_start <= pattern_stop;
     pattern_stop <= body_start; body_start <= body_stop; body_stop <= len}
    Arms_more(len, count + 1) of (int pattern_start, int pattern_stop, int body_start,
      int body_stop, bool, bool, arms(len, count))

(* Where the scan of a match is: in a pattern that starts at pattern_start, or in a body, with
   the stop of its last token; every place is at most at *)
datavtype arm_place(at:int) =
  | {pattern_start:nat | pattern_start <= at} In_pattern(at) of (int pattern_start)
  | {pattern_start,pattern_stop,body_start,body_stop:nat | pattern_start <= pattern_stop;
     pattern_stop <= body_start; body_start <= body_stop; body_stop <= at}
    In_body(at) of (int pattern_start, int pattern_stop, int body_start, int body_stop)

(* A pattern that starts at pattern_start, the scan at at *)
fn _pattern_at {pattern_start,at:nat | pattern_start <= at}
  (pattern_start: int pattern_start, at: int at): arm_place(at) = In_pattern(pattern_start)

(* A body whose last token stops at at *)
fn _body_at {pattern_start,pattern_stop,body_start,at:nat | pattern_start <= pattern_stop;
  pattern_stop <= body_start; body_start <= at}
  (pattern_start: int pattern_start, pattern_stop: int pattern_stop, body_start: int body_start,
   at: int at): arm_place(at) = In_body(pattern_start, pattern_stop, body_start, at)

(* The arms of the match so far, with the arm the scan is in added when it is in a body *)
fn _with_arm {len:nat}{at:nat | at <= len}{count:nat}
  (place: arm_place(at), excluded: bool, pending: arms(len, count)): [after:nat] arms(len, after) =
  case+ place of
  | ~In_pattern(_) => pending
  | ~In_body(pattern_start, pattern_stop, body_start, body_stop) =>
    Arms_more(pattern_start, pattern_stop, body_start, body_stop, excluded, false, pending)

(* The arms of a match that has ended, moved to found, each told whether the match is one of
   constructors *)
fun _moved {len:nat}{count,found_count:nat} .<count>.
  (pending: arms(len, count), constructors: bool, found: arms(len, found_count))
  : arms(len, count + found_count) =
  case+ pending of
  | ~Arms_end() => found
  | ~Arms_more(pattern_start, pattern_stop, body_start, body_stop, excluded, _, rest) =>
    _moved(rest, constructors,
      Arms_more(pattern_start, pattern_stop, body_start, body_stop, excluded, constructors, found))

(* The place, its body (when it is in one) taken to stop *)
fn _advanced {at,stop:nat | at <= stop} (place: arm_place(at), stop: int stop): arm_place(stop) =
  case+ place of
  | ~In_pattern(pattern_start) => _pattern_at(pattern_start, stop)
  | ~In_body(pattern_start, pattern_stop, body_start, _) => _body_at(pattern_start, pattern_stop, body_start, stop)

(* The ifs open in a body after the token text[start, stop) at the match's level *)
fn _ifs_after {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (text: !$A.borrow(byte, l, n), start: int start, stop: int stop, ifs: int): int =
  if span_is(text, start, stop, "if") then ifs + 1
  else if span_is(text, start, stop, "else") then ifs - 1
  else ifs

(* The end of the match the scan is in: where it ends, and found with its arms *)
fn _ended {len:nat}{at:nat | at <= len}{count,found_count:nat}{stop:nat | stop <= len}
  (stop: int stop, place: arm_place(at), excluded: bool, constructors: bool,
   pending: arms(len, count), found: arms(len, found_count))
  : [after:nat] @(int stop, arms(len, after)) =
  @(stop, _moved(_with_arm(place, excluded, pending), constructors, found))

(* The matches whose bodies the scan of _match_arms is in, the innermost first, each told by the
   place of the arm its nested match is in, its depth, its ifs, whether an arm so far has a
   constructor pattern, and its arms so far; count of them. at is where the innermost one's place
   is (0 when there is none), and the place of each is at most that of the one inside it *)
datavtype outer_matches(len:int, int, int) =
  | Outer_matches_none(len, 0, 0)
  | {count:nat}{at:nat}{inner_at:nat | inner_at <= at}{depth:nat}{pending_count:nat}
    Outer_matches_more(len, at, count + 1) of (int depth, int, arm_place(at), bool,
      arms(len, pending_count), outer_matches(len, inner_at, count))

(* The token of text[i, len) for the scan of a match, depth below its level and ifs open in the
   body at its level: one that ends the match (a token that ends a match, a then or an else that
   no if of the body opened, a closer at its level, or the end of the text), a closer below its
   level, or another token *)
datavtype match_token(i:int, len:int, depth:int) =
  | {start:nat | i <= start; start <= len} Match_ends(i, len, depth) of (int start)
  | {start,stop:nat | i <= start; start < stop; stop < len; depth > 0}
    Match_nests_out(i, len, depth) of (int start, int stop)
  | {start,stop:nat | i <= start; start < stop; stop < len} Match_goes_on(i, len, depth) of (int start, int stop)

fn _match_token {l:agz}{n:pos}{len:nat | len <= n}{i:nat | i <= len}{depth:nat}
  (text: !$A.borrow(byte, l, n), len: int len, i: int i, depth: int depth, ifs: int)
  : match_token(i, len, depth) = let
  val @(start, stop) = next_token(text, len, i)
in
  if stop >= len then Match_ends(start)
  else if depth = 0 && (_ends_match(text, start, stop)
    || (ifs <= 0 && (span_is(text, start, stop, "then") || span_is(text, start, stop, "else")))) then
    Match_ends(start)
  else if depth = 0 && span_is(text, start, stop, "|") then Match_goes_on(start, stop)
  else if _opens(text, start, stop) then Match_goes_on(start, stop)
  else if _closes(text, start, stop) then
    (if depth = 0 then Match_ends(start) else Match_nests_out(start, stop))
  else Match_goes_on(start, stop)
end

(* The arms of the match whose arms start at i (after its "of"), in the bodies of the matches
   outer holds: where the outermost match ends (the token that ends it is not taken), and found
   with the arms of the matches and of the matches in their bodies. depth is the nesting below the
   match's level; ifs is how many ifs the body the scan is in opened at the match's level;
   constructors says whether an arm so far has a constructor pattern; pending holds the arms so
   far. A match in a body is held in outer and a tail call reads on, so the stack does not grow
   with the nesting (keyword: text-lint tail calls, #1219) *)
fun _match_arms {l:agz}{n:pos}{len:nat | len <= n}{i:nat | i <= len}{at:nat | at <= i}{depth:nat}
  {count,found_count:nat}{outer_at:nat | outer_at <= at}{outer_count:nat} .<len - i, outer_count>.
  (text: !$A.borrow(byte, l, n), len: int len, i: int i, depth: int depth, excluded: bool,
   ifs: int, place: arm_place(at), constructors: bool, pending: arms(len, count),
   found: arms(len, found_count), outer: outer_matches(len, outer_at, outer_count))
  : [j:nat | i <= j; j <= len][after:nat] @(int j, arms(len, after)) =
  case+ _match_token(text, len, i, depth, ifs) of
  | ~Match_ends(start) =>
    (case+ outer of
     | ~Outer_matches_none() => _ended(start, place, excluded, constructors, pending, found)
     | ~Outer_matches_more(outer_depth, outer_ifs, outer_place, outer_constructors, outer_pending, rest) =>
       _match_arms(text, len, start, outer_depth, excluded, outer_ifs, _advanced(outer_place, start),
         outer_constructors, outer_pending, _moved(_with_arm(place, excluded, pending), constructors, found),
         rest))
  | ~Match_nests_out(_, stop) =>
    _match_arms(text, len, stop, depth - 1, excluded, ifs, _advanced(place, stop), constructors, pending, found,
      outer)
  | ~Match_goes_on(start, stop) =>
    if depth = 0 && span_is(text, start, stop, "|") then
      _match_arms(text, len, stop, 0, excluded, 0, _pattern_at(stop, stop),
        constructors || is_constructor_pattern(text, len, stop), _with_arm(place, excluded, pending), found,
        outer)
    else if _opens(text, start, stop) then
      _match_arms(text, len, stop, depth + 1, excluded, ifs, _advanced(place, stop), constructors, pending, found,
        outer)
    else
      (case+ place of
       | ~In_pattern(pattern_start) =>
         if depth = 0 && span_is(text, start, stop, "=>") then
           _match_arms(text, len, stop, 0, excluded, 0, _body_at(pattern_start, start, stop, stop),
             constructors, pending, found, outer)
         else _match_arms(text, len, stop, depth, excluded, ifs, _pattern_at(pattern_start, stop),
           constructors, pending, found, outer)
       | ~In_body(pattern_start, pattern_stop, body_start, _) =>
         if is_case(text, start, stop) then let
           val arms_start = _of_stop(text, len, stop, 0)
         in
           _match_arms(text, len, arms_start, 0, excluded, 0, _pattern_at(arms_start, arms_start), false,
             Arms_end(), found, Outer_matches_more(depth, ifs, _body_at(pattern_start, pattern_stop, body_start,
               stop), constructors, pending, outer))
         end
         else
           _match_arms(text, len, stop, depth, excluded,
             (if depth = 0 then _ifs_after(text, start, stop, ifs) else ifs),
             _body_at(pattern_start, pattern_stop, body_start, stop), constructors, pending, found, outer))

(* A name that starts a proof *)
fn _is_proof_word {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (text: !$A.borrow(byte, l, n), start: int start, stop: int stop): bool =
  span_is(text, start, stop, "prfn") || span_is(text, start, stop, "prfun")
  || span_is(text, start, stop, "primplement") || span_is(text, start, stop, "praxi")
  || span_is(text, start, stop, "prval")

(* The arms of every match of text[i, len), added to found; proof says the top-level declaration
   is a proof's, tests that the scan is in a $UNITTEST.run block *)
fun _walk_arms {l:agz}{n:pos}{len:nat | len <= n}{i:nat | i <= len}{depth:nat}{count:nat}
  .<len - i>.
  (text: !$A.borrow(byte, l, n), len: int len, i: int i, depth: int depth, proof: bool,
   tests: bool, found: arms(len, count)): [after:nat] arms(len, after) = let
  val @(start, stop) = next_token(text, len, i)
in
  if stop >= len then found
  else if is_case(text, start, stop) then let
    val arms_start = _of_stop(text, len, stop, 0)
    val @(match_stop, with_match) =
      _match_arms(text, len, arms_start, 0, proof || tests, 0, _pattern_at(arms_start, arms_start),
        false, Arms_end(), found, Outer_matches_none())
  in _walk_arms(text, len, match_stop, depth, proof, tests, with_match) end
  else if _opens(text, start, stop) then _walk_arms(text, len, stop, depth + 1, proof, tests, found)
  else if _closes(text, start, stop) then
    (if depth = 0 then _walk_arms(text, len, stop, 0, proof, tests, found)
     else _walk_arms(text, len, stop, depth - 1, proof, tests && depth > 1, found))
  else if depth = 0 && span_is(text, start, stop, "$UNITTEST.run") then
    _walk_arms(text, len, stop, 0, false, true, found)
  else if depth = 0 && _starts_declaration(text, start, stop) then
    _walk_arms(text, len, stop, 0, _is_proof_word(text, start, stop), tests, found)
  else _walk_arms(text, len, stop, depth, proof, tests, found)
end

(* The arms of the matches of text[0, len), the last first *)
#pub fn arms_of {l:agz}{n:pos}{len:nat | len <= n}
  (text: !$A.borrow(byte, l, n), len: int len): [count:nat] arms(len, count)

implement arms_of (text, len) = _walk_arms(text, len, 0, 0, false, false, Arms_end())

(* The definitions of a file of len bytes, count of them: each a fn, a fun or an implement at the
   top level, outside tests, with a body (an = at its level) and at least DEFINITION_LEAST tokens,
   as text[start, stop) *)
#pub datavtype definitions(len:int, int) =
  | Definitions_end(len, 0)
  | {count:nat}{start,stop:nat | start <= stop; stop <= len}
    Definitions_more(len, count + 1) of (int start, int stop, definitions(len, count))

(* A definition shorter than this is a call or a constant, not a copy worth a finding *)
#pub macdef DEFINITION_LEAST = 40

(* The definition the scan is in: its start, the stop of its last token, whether an = at its level
   was seen and how many tokens it has *)
datavtype open_definition(at:int) =
  | No_definition(at)
  | {start,last:nat | start <= last; last <= at}
    Open_definition(at) of (int start, int last, bool, int)

fn _none_at {at:nat} (at: int at): open_definition(at) = No_definition()

fn _opened_at {start,at:nat | start <= at} (start: int start, at: int at): open_definition(at) =
  Open_definition(start, at, false, 1)

(* found, with the open definition when it is one *)
fn _with_definition {len:nat}{at:nat | at <= len}{count:nat}
  (open: open_definition(at), found: definitions(len, count)): [after:nat] definitions(len, after) =
  case+ open of
  | ~No_definition() => found
  | ~Open_definition(start, last, has_body, tokens) =>
    if has_body && tokens >= DEFINITION_LEAST then Definitions_more(start, last, found)
    else found

(* The open definition after its token text[start, stop) at the given depth *)
fn _definition_after {l:agz}{n:pos}{at,start,stop:nat | at <= start; start <= stop; stop <= n}
  (text: !$A.borrow(byte, l, n), open: open_definition(at), depth: int, start: int start,
   stop: int stop): open_definition(stop) =
  case+ open of
  | ~No_definition() => No_definition()
  | ~Open_definition(first, _, has_body, tokens) =>
    Open_definition(first, stop, has_body || (depth = 0 && span_is(text, start, stop, "=")), tokens + 1)

fun _walk_definitions {l:agz}{n:pos}{len:nat | len <= n}{i:nat | i <= len}{at:nat | at <= i}
  {depth:nat}{count:nat} .<len - i>.
  (text: !$A.borrow(byte, l, n), len: int len, i: int i, depth: int depth, tests: bool,
   open: open_definition(at), found: definitions(len, count)): [after:nat] definitions(len, after) = let
  val @(start, stop) = next_token(text, len, i)
in
  if stop >= len then _with_definition(open, found)
  else if _opens(text, start, stop) then
    _walk_definitions(text, len, stop, depth + 1, tests, _definition_after(text, open, depth, start, stop), found)
  else if _closes(text, start, stop) then
    (if depth = 0 then
       _walk_definitions(text, len, stop, 0, tests, _definition_after(text, open, 0, start, stop), found)
     else _walk_definitions(text, len, stop, depth - 1, tests && depth > 1,
       _definition_after(text, open, depth, start, stop), found))
  else if depth = 0 && span_is(text, start, stop, "$UNITTEST.run") then
    _walk_definitions(text, len, stop, 0, true, _none_at(stop), _with_definition(open, found))
  else if depth = 0 && _starts_declaration(text, start, stop) then
    (if ~tests && (span_is(text, start, stop, "fn") || span_is(text, start, stop, "fun")
        || span_is(text, start, stop, "implement")) then
       _walk_definitions(text, len, stop, 0, tests, _opened_at(start, stop), _with_definition(open, found))
     else _walk_definitions(text, len, stop, 0, tests, _none_at(stop), _with_definition(open, found)))
  else _walk_definitions(text, len, stop, depth, tests, _definition_after(text, open, depth, start, stop), found)
end

(* The definitions of text[0, len), the last first *)
#pub fn definitions_of {l:agz}{n:pos}{len:nat | len <= n}
  (text: !$A.borrow(byte, l, n), len: int len): [count:nat] definitions(len, count)

implement definitions_of (text, len) = _walk_definitions(text, len, 0, 0, false, _none_at(0), Definitions_end())

(* The name of the definition (a fn, a fun or an implement at the top level) that the scan of
   text[0, len) from i is in when it reaches target, as text[name_start, name_stop), the name of the
   last such definition before target: the span found so far when there is none *)
fun _name_before {l:agz}{n:pos}{len:nat | len <= n}{i:nat | i <= len}
  {found_start,found_stop:nat | found_start <= found_stop; found_stop <= len; found_stop - found_start <= 4096}
  .<len - i>.
  (text: !$A.borrow(byte, l, n), len: int len, i: int i, target: int, depth: int, named: bool,
   found_start: int found_start, found_stop: int found_stop)
  : [name_start,name_stop:nat | name_start <= name_stop; name_stop <= len; name_stop - name_start <= 4096]
    @(int name_start, int name_stop) = let
  val @(start, stop) = next_token(text, len, i)
in
  if start >= target then @(found_start, found_stop)
  else if stop >= len then @(found_start, found_stop)
  else if named then
    (if ~is_name(text, start, stop) then
       _name_before(text, len, stop, target, depth, false, found_start, found_stop)
     else if stop - start > 4096 then
       _name_before(text, len, stop, target, depth, false, found_start, found_stop)
     else _name_before(text, len, stop, target, depth, false, start, stop))
  else if _opens(text, start, stop) then
    _name_before(text, len, stop, target, depth + 1, false, found_start, found_stop)
  else if _closes(text, start, stop) then
    _name_before(text, len, stop, target, (if depth > 0 then depth - 1 else 0), false, found_start, found_stop)
  else if depth = 0 && (span_is(text, start, stop, "fn") || span_is(text, start, stop, "fun")
      || span_is(text, start, stop, "implement")) then
    _name_before(text, len, stop, target, depth, true, found_start, found_stop)
  else _name_before(text, len, stop, target, depth, false, found_start, found_stop)
end

(* The name of the definition that holds the place target of text[0, len), without the _ it
   starts with, as text[name_start, name_stop); empty when no definition comes before target *)
#pub fn definition_name_of {l:agz}{n:pos}{len:nat | len <= n}
  (text: !$A.borrow(byte, l, n), len: int len, target: int)
  : [name_start,name_stop:nat | name_start <= name_stop; name_stop <= len; name_stop - name_start <= 4096]
    @(int name_start, int name_stop)

implement definition_name_of (text, len, target) = let
  val @(start, stop) = _name_before(text, len, 0, target, 0, false, 0, 0)
in
  if start >= stop then @(start, stop)
  else if _byte(text, start) = 95 then @(start + 1, stop)
  else @(start, stop)
end

(* A name whose words a copy keeps: the rest of the names may differ *)
fn _is_keyword {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (text: !$A.borrow(byte, l, n), start: int start, stop: int stop): bool =
  span_is(text, start, stop, "let") || span_is(text, start, stop, "in")
  || span_is(text, start, stop, "end") || span_is(text, start, stop, "if")
  || span_is(text, start, stop, "then") || span_is(text, start, stop, "else")
  || span_is(text, start, stop, "of") || span_is(text, start, stop, "lam")
  || span_is(text, start, stop, "llam") || span_is(text, start, stop, "begin")
  || span_is(text, start, stop, "where") || span_is(text, start, stop, "and")
  || span_is(text, start, stop, "fix") || is_case(text, start, stop)
  || _starts_declaration(text, start, stop) || span_is(text, start, stop, "val+")
  || span_is(text, start, stop, "val-")

(* What of a token a copy keeps: 0 its text (a keyword or a symbol); else only what it is, 1 a
   name, 2 a number, 3 a string, 4 a char *)
fn _class_of {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (text: !$A.borrow(byte, l, n), start: int start, stop: int stop): int =
  if start >= stop then 0
  else if is_name(text, start, stop) then (if _is_keyword(text, start, stop) then 0 else 1)
  else if _is_digit(_byte(text, start)) then 2
  else if is_string(text, start, stop) then 3
  else if _byte(text, start) = 39 && stop - start >= 3 then 4
  else 0

fun _same_from {first_loc,second_loc:agz}{first_size,second_size:pos}
  {first_stop:nat | first_stop <= first_size}{second_stop:nat | second_stop <= second_size}
  {i:nat | i <= first_stop}{j:nat | j <= second_stop} .<first_stop - i>.
  (first: !$A.borrow(byte, first_loc, first_size), first_stop: int first_stop, i: int i,
   second: !$A.borrow(byte, second_loc, second_size), second_stop: int second_stop, j: int j): bool = let
  val @(first_start, first_end) = next_token(first, first_stop, i)
  val @(second_start, second_end) = next_token(second, second_stop, j)
  val first_class = _class_of(first, first_start, first_end)
  val same =
    (if first_class <> _class_of(second, second_start, second_end) then false
     else if first_class > 0 then true
     else spans_equal(first, first_start, first_end, second, second_start, second_end)): bool
in
  if ~same then false
  else if first_start >= first_end then second_start >= second_end
  else if first_end >= first_stop then
    (let val @(last_start, last_stop) = next_token(second, second_stop, second_end) in last_start >= last_stop end)
  else _same_from(first, first_stop, first_end, second, second_stop, second_end)
end

(* Whether first[first_start, first_stop) and second[second_start, second_stop) have the same
   tokens, names and constants aside: a copy (both may be one text) *)
#pub fn same_tokens {first_loc,second_loc:agz}{first_size,second_size:pos}
  {first_start,first_stop:nat | first_start <= first_stop; first_stop <= first_size}
  {second_start,second_stop:nat | second_start <= second_stop; second_stop <= second_size}
  (first: !$A.borrow(byte, first_loc, first_size), first_start: int first_start, first_stop: int first_stop,
   second: !$A.borrow(byte, second_loc, second_size), second_start: int second_start,
   second_stop: int second_stop): bool

implement same_tokens (first, first_start, first_stop, second, second_start, second_stop) =
  _same_from(first, first_stop, first_start, second, second_stop, second_start)

fun _line_from {l:agz}{n:pos}{position:nat | position <= n}{i:nat | i <= position} .<position - i>.
  (text: !$A.borrow(byte, l, n), position: int position, i: int i, line: int): int =
  if i >= position then line
  else _line_from(text, position, i + 1, (if _byte(text, i) = 10 then line + 1 else line))

(* The line of text[position], counted from 1 *)
#pub fn line_of {l:agz}{n:pos}{position:nat | position <= n}
  (text: !$A.borrow(byte, l, n), position: int position): int

implement line_of (text, position) = _line_from(text, position, 0, 1)
