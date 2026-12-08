(* source -- the tokens, the matches and the definitions of a bats source file, for the review
   checks (bats-lang/repository-prototype#940). Keyword: text-lint review.

   A token is a name (letters, digits, _ and ', with a leading $ or # and dots inside: $A.read,
   #pub; case+ and val- are one name), a number, a string literal, a char literal or a symbol (=>,
   ||, an opener @( '( and the like, else one byte); blanks, (* comments *) (nested) and // line
   comments are between tokens. Nesting is counted by the openers (, [, {, @(, @[, @{, '(, '[, '{,
   let, begin and local) and the closers ), ], } and end.

   The arms of a match: after the "of" of a case (case, case+ or case-), each arm is a pattern up to
   its => and a body up to the next | of the match, as ATS reads them: a nested case without
   brackets takes every arm after it. A match ends at a closer of its own level, at a , or ; of its
   level, at a then or an else of its level that no if of its bodies opened, and at a name that
   starts a declaration (val, var, prval, in, and, where, fn, fun, implement and the rest of
   _ends_match). A match in a $UNITTEST.run block or in a proof (prfn, prfun, primplement, praxi,
   prval) is a test's or a proof's, which the mutants of review.bats leave alone.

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

(* What a token is *)
#pub datatype token_kind =
  | Token_name
  | Token_number
  | Token_string
  | Token_char
  | Token_symbol
  | Token_none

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

(* A token that starts with a quote at start < len: a char literal ('x' or '\x'), else a symbol *)
fn _quoted {l:agz}{n:pos}{len:nat | len <= n}{start:nat | start < len}
  (text: !$A.borrow(byte, l, n), len: int len, start: int start)
  : [j:nat | start < j; j <= len] @(token_kind, int j) =
  if start + 3 >= len then let val stop = _symbol_stop(text, len, start) in @(Token_symbol(), stop) end
  else if _byte(text, start + 2) = 39 then @(Token_char(), start + 3)
  else if _byte(text, start + 1) = 92 && _byte(text, start + 3) = 39 then @(Token_char(), start + 4)
  else let val stop = _symbol_stop(text, len, start) in @(Token_symbol(), stop) end

(* The token of text[0, len) that is first at or after i: its kind, start and stop. A token that
   is there is not empty; Token_none is the end, at len. *)
#pub fn next_token {l:agz}{n:pos}{len:nat | len <= n}{i:nat | i <= len}
  (text: !$A.borrow(byte, l, n), len: int len, i: int i)
  : [start,stop:nat | i <= start; start <= stop; stop <= len; start < stop || stop == len]
    @(token_kind, int start, int stop)

implement next_token (text, len, i) = let
  val start = _blank_stop(text, len, i)
in
  if start >= len then @(Token_none(), len, len)
  else let
    val first = _byte(text, start)
  in
    if _is_letter(first) || first = 95 || first = 36 || first = 35 then let
      val stop = _signed_stop(text, len, start, _name_stop(text, len, start + 1))
    in @(Token_name(), start, stop) end
    else if _is_digit(first) then let
      val stop = _name_stop(text, len, start + 1)
    in @(Token_number(), start, stop) end
    else if first = 34 then let
      val stop = _string_stop(text, len, start + 1)
    in @(Token_string(), start, stop) end
    else if first = 39 then let
      val @(kind, stop) = _quoted(text, len, start)
    in @(kind, start, stop) end
    else let
      val stop = _symbol_stop(text, len, start)
    in @(Token_symbol(), start, stop) end
  end
end

(* How a token changes the nesting *)
#pub datatype nesting =
  | Opens
  | Closes
  | Keeps

#pub fn nesting_of {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (text: !$A.borrow(byte, l, n), kind: token_kind, start: int start, stop: int stop): nesting

implement nesting_of (text, kind, start, stop) =
  case+ kind of
  | Token_symbol() =>
    if span_is(text, start, stop, "(") || span_is(text, start, stop, "[")
       || span_is(text, start, stop, "{") || span_is(text, start, stop, "@(")
       || span_is(text, start, stop, "@[") || span_is(text, start, stop, "@{")
       || span_is(text, start, stop, "'(") || span_is(text, start, stop, "'[")
       || span_is(text, start, stop, "'{") then Opens()
    else if span_is(text, start, stop, ")") || span_is(text, start, stop, "]")
       || span_is(text, start, stop, "}") then Closes()
    else Keeps()
  | Token_name() =>
    if span_is(text, start, stop, "let") || span_is(text, start, stop, "begin")
       || span_is(text, start, stop, "local") then Opens()
    else if span_is(text, start, stop, "end") then Closes()
    else Keeps()
  | Token_number() => Keeps()
  | Token_string() => Keeps()
  | Token_char() => Keeps()
  | Token_none() => Keeps()

fn _is_case {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (text: !$A.borrow(byte, l, n), kind: token_kind, start: int start, stop: int stop): bool =
  case+ kind of
  | Token_name() =>
    span_is(text, start, stop, "case") || span_is(text, start, stop, "case+")
    || span_is(text, start, stop, "case-")
  | Token_number() => false
  | Token_string() => false
  | Token_char() => false
  | Token_symbol() => false
  | Token_none() => false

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
  (text: !$A.borrow(byte, l, n), kind: token_kind, start: int start, stop: int stop): bool =
  case+ kind of
  | Token_name() =>
    _starts_declaration(text, start, stop) || span_is(text, start, stop, "in")
    || span_is(text, start, stop, "where") || span_is(text, start, stop, "val+")
    || span_is(text, start, stop, "val-")
  | Token_symbol() => span_is(text, start, stop, ",") || span_is(text, start, stop, ";")
  | Token_none() => true
  | Token_number() => false
  | Token_string() => false
  | Token_char() => false

(* What a pattern matches *)
#pub datatype pattern_kind =
  | Constructor_pattern (* a name with arguments, a qualified name or a capitalised name *)
  | Default_pattern (* _ or a lowercase name alone: anything *)
  | Other_pattern (* a literal, a tuple, true, false or a guarded name *)

(* The kind of the pattern text[start, stop) *)
#pub fn pattern_kind_of {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (text: !$A.borrow(byte, l, n), start: int start, stop: int stop): pattern_kind

(* The first token of text[start, stop) that is not ~ *)
fn _past_tilde {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (text: !$A.borrow(byte, l, n), start: int start, stop: int stop)
  : [s,e:nat | start <= s; s <= e; e <= stop] @(token_kind, int s, int e) = let
  val @(kind, first_start, first_stop) = next_token(text, stop, start)
in
  if span_is(text, first_start, first_stop, "~") then next_token(text, stop, first_stop)
  else @(kind, first_start, first_stop)
end

implement pattern_kind_of (text, start, stop) = let
  val @(name_kind, name_start, name_stop) = _past_tilde(text, start, stop)
  val @(_, after_start, after_stop) = next_token(text, stop, name_stop)
in
  case+ name_kind of
  | Token_name() =>
    if span_is(text, name_start, name_stop, "_") then
      (if after_start >= stop then Default_pattern() else Other_pattern())
    else if span_is(text, name_start, name_stop, "true") || span_is(text, name_start, name_stop, "false") then
      Other_pattern()
    else if name_start >= name_stop then Other_pattern()
    else if _byte(text, name_start) = 36 || (_byte(text, name_start) >= 65 && _byte(text, name_start) <= 90) then
      Constructor_pattern()
    else if span_is(text, after_start, after_stop, "(") then Constructor_pattern()
    else if after_start >= stop then Default_pattern()
    else Other_pattern()
  | Token_number() => Other_pattern()
  | Token_string() => Other_pattern()
  | Token_char() => Other_pattern()
  | Token_symbol() => Other_pattern()
  | Token_none() => Other_pattern()
end

(* The arms of the matches of a file of len bytes, count of them: for each, the pattern
   text[pattern_start, pattern_stop) before its =>, the body text[body_start, body_stop) after it,
   what the pattern matches, whether its match is a test's or a proof's, and whether its match is
   one of constructors (an arm of it has a constructor pattern) *)
#pub datavtype arms(len:int, int) =
  | Arms_end(len, 0)
  | {count:nat}{pattern_start,pattern_stop,body_start,body_stop:nat | pattern_start <= pattern_stop;
     pattern_stop <= body_start; body_start <= body_stop; body_stop <= len}
    Arms_more(len, count + 1) of (int pattern_start, int pattern_stop, int body_start,
      int body_stop, pattern_kind, bool, bool, arms(len, count))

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
  (place: arm_place(at), kind: pattern_kind, excluded: bool, pending: arms(len, count))
  : [after:nat] arms(len, after) =
  case+ place of
  | ~In_pattern(_) => pending
  | ~In_body(pattern_start, pattern_stop, body_start, body_stop) =>
    Arms_more(pattern_start, pattern_stop, body_start, body_stop, kind, excluded, false, pending)

(* The arms of a match that has ended, moved to found, each told whether the match is one of
   constructors *)
fun _moved {len:nat}{count,found_count:nat} .<count>.
  (pending: arms(len, count), constructors: bool, found: arms(len, found_count))
  : arms(len, count + found_count) =
  case+ pending of
  | ~Arms_end() => found
  | ~Arms_more(pattern_start, pattern_stop, body_start, body_stop, kind, excluded, _, rest) =>
    _moved(rest, constructors,
      Arms_more(pattern_start, pattern_stop, body_start, body_stop, kind, excluded, constructors, found))

(* The place, its body (when it is in one) taken to stop *)
fn _advanced {at,stop:nat | at <= stop} (place: arm_place(at), stop: int stop): arm_place(stop) =
  case+ place of
  | ~In_pattern(pattern_start) => _pattern_at(pattern_start, stop)
  | ~In_body(pattern_start, pattern_stop, body_start, _) => _body_at(pattern_start, pattern_stop, body_start, stop)

(* After the case token that stops at i: the place after its "of" (at its level), else len *)
fun _of_stop {l:agz}{n:pos}{len:nat | len <= n}{i:nat | i <= len}{depth:nat} .<len - i>.
  (text: !$A.borrow(byte, l, n), len: int len, i: int i, depth: int depth)
  : [j:nat | i <= j; j <= len] int j = let
  val @(kind, start, stop) = next_token(text, len, i)
in
  if stop >= len then len
  else if depth = 0 && span_is(text, start, stop, "of") then stop
  else
    (case+ nesting_of(text, kind, start, stop) of
     | Opens() => _of_stop(text, len, stop, depth + 1)
     | Closes() => if depth > 0 then _of_stop(text, len, stop, depth - 1) else stop
     | Keeps() => _of_stop(text, len, stop, depth))
end

(* then or else *)
fn _is_branch_word {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (text: !$A.borrow(byte, l, n), start: int start, stop: int stop): bool =
  span_is(text, start, stop, "then") || span_is(text, start, stop, "else")

(* The ifs open in a body after the token text[start, stop) at the match's level *)
fn _ifs_after {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (text: !$A.borrow(byte, l, n), start: int start, stop: int stop, ifs: int): int =
  if span_is(text, start, stop, "if") then ifs + 1
  else if span_is(text, start, stop, "else") then ifs - 1
  else ifs

fn _is_constructor (kind: pattern_kind): bool =
  case+ kind of
  | Constructor_pattern() => true
  | Default_pattern() => false
  | Other_pattern() => false

(* The end of the match the scan is in: where it ends, and found with its arms *)
fn _ended {len:nat}{at:nat | at <= len}{count,found_count:nat}{stop:nat | stop <= len}
  (stop: int stop, place: arm_place(at), kind: pattern_kind, excluded: bool, constructors: bool,
   pending: arms(len, count), found: arms(len, found_count))
  : [after:nat] @(int stop, arms(len, after)) = let
  val with_last = _with_arm(place, kind, excluded, pending)
in @(stop, _moved(with_last, constructors, found)) end

(* The arms of the match whose arms start at i (after its "of"): where the match ends (the token
   that ends it is not taken), and found with the arms of the match and of the matches in its
   bodies. depth is the nesting below the match's level; kind is what the pattern of the arm the
   scan is in matches; ifs is how many ifs its body opened at the match's level; constructors says
   whether an arm so far has a constructor pattern; pending holds the arms so far. *)
fun _match_arms {l:agz}{n:pos}{len:nat | len <= n}{i:nat | i <= len}{at:nat | at <= i}{depth:nat}
  {count,found_count:nat} .<len - i>.
  (text: !$A.borrow(byte, l, n), len: int len, i: int i, depth: int depth, excluded: bool,
   ifs: int, place: arm_place(at), kind: pattern_kind, constructors: bool,
   pending: arms(len, count), found: arms(len, found_count))
  : [j:nat | i <= j; j <= len][after:nat] @(int j, arms(len, after)) = let
  val @(token, start, stop) = next_token(text, len, i)
in
  if stop >= len then _ended(start, place, kind, excluded, constructors, pending, found)
  else if depth = 0 && (_ends_match(text, token, start, stop)
    || (ifs <= 0 && _is_branch_word(text, start, stop))) then
    _ended(start, place, kind, excluded, constructors, pending, found)
  else if depth = 0 && span_is(text, start, stop, "|") then
    _match_arms(text, len, stop, 0, excluded, 0, _pattern_at(stop, stop), Other_pattern(), constructors,
      _with_arm(place, kind, excluded, pending), found)
  else
    (case+ nesting_of(text, token, start, stop) of
     | Opens() =>
       _match_arms(text, len, stop, depth + 1, excluded, ifs, _advanced(place, stop), kind,
         constructors, pending, found)
     | Closes() =>
       if depth = 0 then _ended(start, place, kind, excluded, constructors, pending, found)
       else _match_arms(text, len, stop, depth - 1, excluded, ifs, _advanced(place, stop), kind,
         constructors, pending, found)
     | Keeps() =>
       (case+ place of
        | ~In_pattern(pattern_start) =>
          if depth = 0 && span_is(text, start, stop, "=>") then let
            val arm_kind = pattern_kind_of(text, pattern_start, start)
          in
            _match_arms(text, len, stop, 0, excluded, 0, _body_at(pattern_start, start, stop, stop),
              arm_kind, constructors || _is_constructor(arm_kind), pending, found)
          end
          else
            _match_arms(text, len, stop, depth, excluded, ifs, _pattern_at(pattern_start, stop), kind,
              constructors, pending, found)
        | ~In_body(pattern_start, pattern_stop, body_start, _) =>
          if _is_case(text, token, start, stop) then let
            val arms_start = _of_stop(text, len, stop, 0)
            val @(nested_stop, nested_found) =
              _match_arms(text, len, arms_start, 0, excluded, 0, _pattern_at(arms_start, arms_start),
                Other_pattern(), false, Arms_end(), found)
          in
            _match_arms(text, len, nested_stop, depth, excluded, ifs,
              _body_at(pattern_start, pattern_stop, body_start, nested_stop), kind, constructors,
              pending, nested_found)
          end
          else
            _match_arms(text, len, stop, depth, excluded,
              (if depth = 0 then _ifs_after(text, start, stop, ifs) else ifs),
              _body_at(pattern_start, pattern_stop, body_start, stop), kind, constructors, pending,
              found)))
end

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
  val @(token, start, stop) = next_token(text, len, i)
in
  if stop >= len then found
  else if _is_case(text, token, start, stop) then let
    val arms_start = _of_stop(text, len, stop, 0)
    val @(match_stop, with_match) =
      _match_arms(text, len, arms_start, 0, proof || tests, 0, _pattern_at(arms_start, arms_start),
        Other_pattern(), false, Arms_end(), found)
  in _walk_arms(text, len, match_stop, depth, proof, tests, with_match) end
  else
    (case+ nesting_of(text, token, start, stop) of
     | Opens() => _walk_arms(text, len, stop, depth + 1, proof, tests, found)
     | Closes() =>
       if depth = 0 then _walk_arms(text, len, stop, 0, proof, tests, found)
       else _walk_arms(text, len, stop, depth - 1, proof, tests && depth > 1, found)
     | Keeps() =>
       if depth = 0 && span_is(text, start, stop, "$UNITTEST.run") then
         _walk_arms(text, len, stop, 0, false, true, found)
       else if depth = 0 && _starts_declaration(text, start, stop) then
         _walk_arms(text, len, stop, 0, _is_proof_word(text, start, stop), tests, found)
       else _walk_arms(text, len, stop, depth, proof, tests, found))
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

fn _opens_definition {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (text: !$A.borrow(byte, l, n), start: int start, stop: int stop): bool =
  span_is(text, start, stop, "fn") || span_is(text, start, stop, "fun")
  || span_is(text, start, stop, "implement")

fun _walk_definitions {l:agz}{n:pos}{len:nat | len <= n}{i:nat | i <= len}{at:nat | at <= i}
  {depth:nat}{count:nat} .<len - i>.
  (text: !$A.borrow(byte, l, n), len: int len, i: int i, depth: int depth, tests: bool,
   open: open_definition(at), found: definitions(len, count)): [after:nat] definitions(len, after) = let
  val @(token, start, stop) = next_token(text, len, i)
in
  if stop >= len then _with_definition(open, found)
  else
    (case+ nesting_of(text, token, start, stop) of
     | Opens() =>
       _walk_definitions(text, len, stop, depth + 1, tests,
         _definition_after(text, open, depth, start, stop), found)
     | Closes() =>
       if depth = 0 then
         _walk_definitions(text, len, stop, 0, tests, _definition_after(text, open, 0, start, stop), found)
       else _walk_definitions(text, len, stop, depth - 1, tests && depth > 1,
         _definition_after(text, open, depth, start, stop), found)
     | Keeps() =>
       if depth = 0 && span_is(text, start, stop, "$UNITTEST.run") then
         _walk_definitions(text, len, stop, 0, true, _none_at(stop), _with_definition(open, found))
       else if depth = 0 && _starts_declaration(text, start, stop) then
         (if ~tests && _opens_definition(text, start, stop) then
            _walk_definitions(text, len, stop, 0, tests, _opened_at(start, stop),
              _with_definition(open, found))
          else _walk_definitions(text, len, stop, 0, tests, _none_at(stop), _with_definition(open, found)))
       else
         _walk_definitions(text, len, stop, depth, tests,
           _definition_after(text, open, depth, start, stop), found))
end

(* The definitions of text[0, len), the last first *)
#pub fn definitions_of {l:agz}{n:pos}{len:nat | len <= n}
  (text: !$A.borrow(byte, l, n), len: int len): [count:nat] definitions(len, count)

implement definitions_of (text, len) = _walk_definitions(text, len, 0, 0, false, _none_at(0), Definitions_end())

(* A name whose words a copy keeps: the rest of the names may differ *)
fn _is_keyword {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (text: !$A.borrow(byte, l, n), start: int start, stop: int stop): bool =
  span_is(text, start, stop, "let") || span_is(text, start, stop, "in")
  || span_is(text, start, stop, "end") || span_is(text, start, stop, "if")
  || span_is(text, start, stop, "then") || span_is(text, start, stop, "else")
  || span_is(text, start, stop, "of") || span_is(text, start, stop, "lam")
  || span_is(text, start, stop, "llam") || span_is(text, start, stop, "begin")
  || span_is(text, start, stop, "where") || span_is(text, start, stop, "and")
  || span_is(text, start, stop, "fix") || _is_case(text, Token_name(), start, stop)
  || _starts_declaration(text, start, stop) || span_is(text, start, stop, "val+")
  || span_is(text, start, stop, "val-")

(* What of a token a copy keeps: its text (a keyword or a symbol), or only the word of its kind
   (a name, a literal) *)
datavtype token_normal =
  | Normal_text
  | Normal_word of (string)

fn _normal_of {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (text: !$A.borrow(byte, l, n), kind: token_kind, start: int start, stop: int stop): token_normal =
  case+ kind of
  | Token_name() => if _is_keyword(text, start, stop) then Normal_text() else Normal_word("name")
  | Token_symbol() => Normal_text()
  | Token_number() => Normal_word("number")
  | Token_string() => Normal_word("string")
  | Token_char() => Normal_word("char")
  | Token_none() => Normal_word("end")

(* Whether two tokens are the same, names and constants aside *)
fn _same_token {first_loc,second_loc:agz}{first_size,second_size:pos}
  {first_start,first_stop:nat | first_start <= first_stop; first_stop <= first_size}
  {second_start,second_stop:nat | second_start <= second_stop; second_stop <= second_size}
  (first: !$A.borrow(byte, first_loc, first_size), first_kind: token_kind,
   first_start: int first_start, first_stop: int first_stop,
   second: !$A.borrow(byte, second_loc, second_size), second_kind: token_kind,
   second_start: int second_start, second_stop: int second_stop): bool =
  case+ _normal_of(first, first_kind, first_start, first_stop) of
  | ~Normal_text() =>
    (case+ _normal_of(second, second_kind, second_start, second_stop) of
     | ~Normal_text() => spans_equal(first, first_start, first_stop, second, second_start, second_stop)
     | ~Normal_word(_) => false)
  | ~Normal_word(first_word) =>
    (case+ _normal_of(second, second_kind, second_start, second_stop) of
     | ~Normal_text() => false
     | ~Normal_word(second_word) => first_word = second_word)

fun _same_from {first_loc,second_loc:agz}{first_size,second_size:pos}
  {first_stop:nat | first_stop <= first_size}{second_stop:nat | second_stop <= second_size}
  {i:nat | i <= first_stop}{j:nat | j <= second_stop} .<first_stop - i>.
  (first: !$A.borrow(byte, first_loc, first_size), first_stop: int first_stop, i: int i,
   second: !$A.borrow(byte, second_loc, second_size), second_stop: int second_stop, j: int j): bool = let
  val @(first_kind, first_start, first_end) = next_token(first, first_stop, i)
  val @(second_kind, second_start, second_end) = next_token(second, second_stop, j)
in
  if ~_same_token(first, first_kind, first_start, first_end, second, second_kind, second_start, second_end) then false
  else if first_start >= first_end then second_start >= second_end
  else if first_end >= first_stop then
    (let val @(_, last_start, last_stop) = next_token(second, second_stop, second_end) in last_start >= last_stop end)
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
