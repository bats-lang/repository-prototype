(* text_lint_tests -- the tests of text-lint (bats-lang/repository-prototype#487), run by
   `bats test` in tools/text-lint. Each check of the lint has a fixture body in tests/bodies
   (a pull request body as a file) and the cases below name the findings the lint gives it,
   word for word; the event cases run lint_event on the files of tests/events. The head is
   the constant _head () in every case. Keyword: text-lint tests. *)

#include "share/atspre_staload.hats"

#use array as A
#use builder as B
#use list as L
#use process as P
#use file as F
#use result as R

staload "changes.sats"
staload "event.sats"
staload "gated.sats"
staload "lint.sats"
staload "review.sats"
staload "support.sats"

fn _test_phrases (): string 29 = "tests/bodies/test-phrases.txt"

fn _head (): string 40 = "0123456789abcdef0123456789abcdef01234567"

fn text_length {text_len:nat} (text: string text_len): int text_len = g1u2i(string1_length(text))

fun _equal_from {l:agz}{n:pos}{used:nat | used <= n}{i:nat | i <= used}{literal_len:nat}
  {at:nat | at + (used - i) <= literal_len} .<used - i>.
  (bytes: !$A.borrow(byte, l, n), used: int used, i: int i, literal: string literal_len,
   at: int at): bool =
  if i >= used then true
  else if byte2int0($A.read<byte>(bytes, i)) = char2int0(string_get_at(literal, at)) then
    _equal_from(bytes, used, i + 1, literal, at + 1)
  else false

fun _chunks_are {chunk_count:nat}{literal_len:nat}{at:nat | at <= literal_len} .<chunk_count>.
  (chunks: $B.rope_sized_list(chunk_count), literal: string literal_len,
   literal_len: int literal_len, at: int at): bool =
  case+ chunks of
  | ~$B.rope_sized_nil() => at = literal_len
  | ~$B.rope_sized_cons(chunk, used, rest) =>
    if at + used <= literal_len then let
      val @(frozen, view) = $A.freeze<byte>(chunk)
      val same = _equal_from(view, used, 0, literal, at)
      val () = $A.drop<byte>(frozen, view)
      val () = $A.free<byte>($A.thaw<byte>(frozen))
    in
      if same then _chunks_are(rest, literal, literal_len, at + used)
      else let val () = $B.rope_sized_list_free(rest) in false end
    end
    else let
      val () = $A.free<byte>(chunk)
      val () = $B.rope_sized_list_free(rest)
    in false end

fn _rope_is {literal_len:nat} (text: $B.sized_rope, literal: string literal_len): bool =
  _chunks_are($B.sized_rope_chunks(text), literal, text_length(literal), 0)

(* The file at the path read whole: the array, its length, whether it was read *)
fn _file {path_len:nat | path_len < 200} (path: string path_len)
  : @(bool, [m:agz] $A.arr(byte, m, $B.BUILDER_CAP), [k:nat | k <= $B.BUILDER_CAP] int k) = let
  var path_builder : $B.builder(0) = $B.create()
  val () = $B.bput(path_builder, path)
  val @(path_array, path_len2) = $B.to_arr(path_builder)
  val @(path_frozen, path_view) = $A.freeze<byte>(path_array)
  var text : $B.builder(0) = $B.create()
  val @(ended, _) = read_file(path_view, path_len2, text)
  val () = $A.drop<byte>(path_frozen, path_view)
  val () = $A.free<byte>($A.thaw<byte>(path_frozen))
  val @(array, used) = $B.to_arr(text)
in
  case+ ended of
  | Read_whole() => @(true, array, used)
  | _ => @(false, array, 0)
end

fn _text {text_len:nat | text_len < 4096} (text: string text_len)
  : @([m:agz] $A.arr(byte, m, $B.BUILDER_CAP), [k:nat | k <= $B.BUILDER_CAP] int k) = let
  var builder : $B.builder(0) = $B.create()
  val () = $B.bput(builder, text)
in $B.to_arr(builder) end

(* Whether the lint of the body in the file (head the constant, phrases the file
   tests/bodies/phrases.txt when phrases) gives that many findings and that text *)
fn _fixture_is {path_len,head_len0,phrases_path_len,expected_len:nat | path_len < 200; head_len0 < 4096; phrases_path_len < 200}
  (path: string path_len, head: string head_len0, phrases_path: string phrases_path_len, count: int, expected: string expected_len)
  : bool = let
  val @(body_ok, body_array, body_len) = _file(path)
  val @(phrases_ok, phrases_array, phrases_len) = _file(phrases_path)
  val @(head_array, head_len) = _text(head)
  val @(body_frozen, body_view) = $A.freeze<byte>(body_array)
  val @(phrases_frozen, phrases_view) = $A.freeze<byte>(phrases_array)
  val @(head_frozen, head_view) = $A.freeze<byte>(head_array)
  val out = $B.sized_rope_create()
  val found = lint_body(body_view, body_len, head_view, head_len, phrases_view, phrases_len, out)
  val () = $A.drop<byte>(body_frozen, body_view)
  val () = $A.free<byte>($A.thaw<byte>(body_frozen))
  val () = $A.drop<byte>(phrases_frozen, phrases_view)
  val () = $A.free<byte>($A.thaw<byte>(phrases_frozen))
  val () = $A.drop<byte>(head_frozen, head_view)
  val () = $A.free<byte>($A.thaw<byte>(head_frozen))
  val same = _rope_is(out, expected)
in body_ok && found = count && same end

(* The same for a body in memory *)
fn _body_is {body_len,expected_len:nat | body_len < 4096}
  (body: string body_len, count: int, expected: string expected_len): bool = let
  val @(body_array, used) = _text(body)
  val @(phrases_array, phrases_used) = _text("")
  val @(head_array, head_len) = _text(_head())
  val @(body_frozen, body_view) = $A.freeze<byte>(body_array)
  val @(phrases_frozen, phrases_view) = $A.freeze<byte>(phrases_array)
  val @(head_frozen, head_view) = $A.freeze<byte>(head_array)
  val out = $B.sized_rope_create()
  val found = lint_body(body_view, used, head_view, head_len, phrases_view, phrases_used, out)
  val () = $A.drop<byte>(body_frozen, body_view)
  val () = $A.free<byte>($A.thaw<byte>(body_frozen))
  val () = $A.drop<byte>(phrases_frozen, phrases_view)
  val () = $A.free<byte>($A.thaw<byte>(phrases_frozen))
  val () = $A.drop<byte>(head_frozen, head_view)
  val () = $A.free<byte>($A.thaw<byte>(head_frozen))
  val same = _rope_is(out, expected)
in found = count && same end

(* The status and the findings lint_event gives the event file *)
fn _event_full {path_len,changes_len0,findings_len,status_len:nat | path_len < 200; changes_len0 < 200}
  (path: string path_len, changes_path: string changes_len0, code: int,
   findings_text: string findings_len, status_text: string status_len): bool = let
  val @(event_ok, event_array, event_len) = _file(path)
  val @(phrases_array, phrases_len) = _text("")
  val @(url_array, url_len) = _text("https://github.com/o/r/actions/runs/1")
  val @(event_frozen, event_view) = $A.freeze<byte>(event_array)
  val @(phrases_frozen, phrases_view) = $A.freeze<byte>(phrases_array)
  val @(url_frozen, url_view) = $A.freeze<byte>(url_array)
  val findings = $B.sized_rope_create()
  val status = $B.sized_rope_create()
  val @(changes_ok, changes_array, changes_len) = _file(changes_path)
  val @(triggers_ok, triggers_array, triggers_len) = _file("gated-triggers.txt")
  val @(base_array, base_len) = _text("tests/gated/base")
  val @(changes_frozen, changes_view) = $A.freeze<byte>(changes_array)
  val @(base_frozen, base_view) = $A.freeze<byte>(base_array)
  val @(triggers_frozen, triggers_view) = $A.freeze<byte>(triggers_array)
  val got = lint_event(event_view, event_len, phrases_view, phrases_len, url_view, url_len,
    changes_view, changes_len, base_view, base_len, triggers_view, triggers_len, findings, status)
  val () = $A.drop<byte>(changes_frozen, changes_view)
  val () = $A.free<byte>($A.thaw<byte>(changes_frozen))
  val () = $A.drop<byte>(base_frozen, base_view)
  val () = $A.free<byte>($A.thaw<byte>(base_frozen))
  val () = $A.drop<byte>(triggers_frozen, triggers_view)
  val () = $A.free<byte>($A.thaw<byte>(triggers_frozen))
  val () = $A.drop<byte>(event_frozen, event_view)
  val () = $A.free<byte>($A.thaw<byte>(event_frozen))
  val () = $A.drop<byte>(phrases_frozen, phrases_view)
  val () = $A.free<byte>($A.thaw<byte>(phrases_frozen))
  val () = $A.drop<byte>(url_frozen, url_view)
  val () = $A.free<byte>($A.thaw<byte>(url_frozen))
  val same_findings = _rope_is(findings, findings_text)
  val same_status = _rope_is(status, status_text)
in event_ok && changes_ok && triggers_ok && got = code && same_findings && same_status end

(* The status and the findings lint_event gives the event file, no workflow changed *)
fn _event_is {path_len,findings_len,status_len:nat | path_len < 200}
  (path: string path_len, code: int, findings_text: string findings_len,
   status_text: string status_len): bool =
  _event_full(path, "tests/gated/changes-empty.diff", code, findings_text, status_text)

(* The findings of the row scratch-run for the event file and the changes file (the base
   checkout is tests/gated/base, the triggers are gated-triggers.txt): the count, and the text *)
fn _gated_is {event_len,changes_len,findings_len:nat | event_len < 200; changes_len < 200}
  (event_path: string event_len, changes_path: string changes_len, count: int,
   findings_text: string findings_len): bool = let
  val @(event_ok, event_array, event_used) = _file(event_path)
  val @(changes_ok, changes_array, changes_used) = _file(changes_path)
  val @(triggers_ok, triggers_array, triggers_used) = _file("gated-triggers.txt")
  val @(base_array, base_used) = _text("tests/gated/base")
  val @(event_frozen, event_view) = $A.freeze<byte>(event_array)
  val @(changes_frozen, changes_view) = $A.freeze<byte>(changes_array)
  val @(triggers_frozen, triggers_view) = $A.freeze<byte>(triggers_array)
  val @(base_frozen, base_view) = $A.freeze<byte>(base_array)
  val out = $B.sized_rope_create()
  val found = lint_gated(event_view, event_used, changes_view, changes_used, base_view, base_used,
    triggers_view, triggers_used, out)
  val () = $A.drop<byte>(event_frozen, event_view)
  val () = $A.free<byte>($A.thaw<byte>(event_frozen))
  val () = $A.drop<byte>(changes_frozen, changes_view)
  val () = $A.free<byte>($A.thaw<byte>(changes_frozen))
  val () = $A.drop<byte>(triggers_frozen, triggers_view)
  val () = $A.free<byte>($A.thaw<byte>(triggers_frozen))
  val () = $A.drop<byte>(base_frozen, base_view)
  val () = $A.free<byte>($A.thaw<byte>(base_frozen))
  val same = _rope_is(out, findings_text)
in event_ok && changes_ok && triggers_ok && found = count && same end

fn _exempt_is {ref_len,login_len:nat | ref_len < 4096; login_len < 4096}
  (ref: string ref_len, login: string login_len): bool = let
  val @(ref_array, ref_used) = _text(ref)
  val @(login_array, login_used) = _text(login)
  val @(ref_frozen, ref_view) = $A.freeze<byte>(ref_array)
  val @(login_frozen, login_view) = $A.freeze<byte>(login_array)
  val exempt = is_exempt(ref_view, ref_used, login_view, login_used)
  val () = $A.drop<byte>(ref_frozen, ref_view)
  val () = $A.free<byte>($A.thaw<byte>(ref_frozen))
  val () = $A.drop<byte>(login_frozen, login_view)
  val () = $A.free<byte>($A.thaw<byte>(login_frozen))
in exempt end


(* The phrases found in the body by the phrases text (lines of the form of the file) *)
fn _hits {phrases_len,body_len:nat | phrases_len < 4096; body_len < 4096}
  (phrase_text: string phrases_len, body_text: string body_len): int = let
  val @(body_array, used) = _text(body_text)
  val @(phrases_array, phrases_used) = _text(phrase_text)
  val @(body_frozen, body_view) = $A.freeze<byte>(body_array)
  val @(phrases_frozen, phrases_view) = $A.freeze<byte>(phrases_array)
  val out = $B.sized_rope_create()
  val found = phrase_findings(body_view, used, phrases_view, phrases_used, out)
  val () = discard_rope(out)
  val () = $A.drop<byte>(body_frozen, body_view)
  val () = $A.free<byte>($A.thaw<byte>(body_frozen))
  val () = $A.drop<byte>(phrases_frozen, phrases_view)
  val () = $A.free<byte>($A.thaw<byte>(phrases_frozen))
in found end

(* The phrases found in the body made of the pieces by the phrases file of the lint *)
fn _real_hits {first_len,second_len:nat | first_len < 4096; second_len < 4096}
  (first: string first_len, second: string second_len): int = let
  var body : $B.builder(0) = $B.create()
  val () = $B.bput(body, first)
  val () = $B.bput(body, second)
  val @(body_array, used) = $B.to_arr(body)
  val @(ok, phrases_array, phrases_used) = _file("phrases.txt")
  val @(body_frozen, body_view) = $A.freeze<byte>(body_array)
  val @(phrases_frozen, phrases_view) = $A.freeze<byte>(phrases_array)
  val out = $B.sized_rope_create()
  val found = phrase_findings(body_view, used, phrases_view, phrases_used, out)
  val () = discard_rope(out)
  val () = $A.drop<byte>(body_frozen, body_view)
  val () = $A.free<byte>($A.thaw<byte>(body_frozen))
  val () = $A.drop<byte>(phrases_frozen, phrases_view)
  val () = $A.free<byte>($A.thaw<byte>(phrases_frozen))
in if ok then found else ~1 end

(* Whether the rope starts with the literal *)
fn _rope_starts {literal_len:nat | literal_len <= 4096} (text: $B.sized_rope, literal: string literal_len): bool =
  case+ $B.sized_rope_chunks(text) of
  | ~$B.rope_sized_nil() => false
  | ~$B.rope_sized_cons(chunk, used, rest) => let
      val n = text_length(literal)
      val @(frozen, view) = $A.freeze<byte>(chunk)
      val same = (if used >= n then _equal_from(view, n, 0, literal, 0) else false): bool
      val () = $A.drop<byte>(frozen, view)
      val () = $A.free<byte>($A.thaw<byte>(frozen))
      val () = $B.rope_sized_list_free(rest)
    in same end

(* Whether the lint of the body in the file, with the phrases file of the lint, gives a
   finding and the first starts with the literal *)
fn _fixture_starts {path_len,beginning_len:nat | path_len < 200; beginning_len <= 4096}
  (path: string path_len, beginning: string beginning_len): bool = let
  val @(body_ok, body_array, body_len) = _file(path)
  val @(phrases_ok, phrases_array, phrases_len) = _file("phrases.txt")
  val @(head_array, head_len) = _text(_head())
  val @(body_frozen, body_view) = $A.freeze<byte>(body_array)
  val @(phrases_frozen, phrases_view) = $A.freeze<byte>(phrases_array)
  val @(head_frozen, head_view) = $A.freeze<byte>(head_array)
  val out = $B.sized_rope_create()
  val found = lint_body(body_view, body_len, head_view, head_len, phrases_view, phrases_len, out)
  val () = $A.drop<byte>(body_frozen, body_view)
  val () = $A.free<byte>($A.thaw<byte>(body_frozen))
  val () = $A.drop<byte>(phrases_frozen, phrases_view)
  val () = $A.free<byte>($A.thaw<byte>(phrases_frozen))
  val () = $A.drop<byte>(head_frozen, head_view)
  val () = $A.free<byte>($A.thaw<byte>(head_frozen))
  val prefixed = _rope_starts(out, beginning)
in body_ok && phrases_ok && found >= 1 && prefixed end

(* Whether every phrase line of phrases[0, used) from start finds its own example (a dash is an
   example built in the tests) *)
fun _examples {l:agz}{n:pos | n <= 524288}{used:nat | used <= n}{start:nat | start <= used} .<used - start>.
  (phrases: !$A.borrow(byte, l, n), used: int used, start: int start): bool = let
  val raw = find_byte(phrases, used, start, 10)
  val ok =
    (if raw <= start then true
     else if byte2int0($A.read<byte>(phrases, start)) = 35 then true
     else let
       val t1 = find_byte(phrases, raw, start, 9)
     in
       if t1 >= raw then false
       else let
         val t2 = find_byte(phrases, raw, t1 + 1, 9)
       in
         if t2 >= raw then false
         else let
           val t3 = find_byte(phrases, raw, t2 + 1, 9)
         in
           if t3 >= raw then false
           else if t3 - t2 = 2 && span_is(phrases, t2 + 1, t3, "-") then true
           else let
             var body : $B.builder(0) = $B.create()
             val () = put_range(phrases, t2 + 1, t3, body)
             val @(body_array, body_len) = $B.to_arr(body)
             var one : $B.builder(0) = $B.create()
             val () = put_range(phrases, start, raw, one)
             val @(one_array, one_len) = $B.to_arr(one)
             val @(body_frozen, body_view) = $A.freeze<byte>(body_array)
             val @(one_frozen, one_view) = $A.freeze<byte>(one_array)
             val out = $B.sized_rope_create()
             val found = phrase_findings(body_view, body_len, one_view, one_len, out)
             val () = discard_rope(out)
             val () = $A.drop<byte>(body_frozen, body_view)
             val () = $A.free<byte>($A.thaw<byte>(body_frozen))
             val () = $A.drop<byte>(one_frozen, one_view)
             val () = $A.free<byte>($A.thaw<byte>(one_frozen))
           in found = 1 end
         end
       end
     end): bool
in
  if ~ok then false
  else if raw >= used then true
  else _examples(phrases, used, raw + 1)
end

(* The original rows (keyword: text-lint original). tests/original/phrases.tsv is a copy of the
   phrases of quire's guidelines, corpus.txt has a text on each line that starts with a tag (the
   line of phrases.txt, the original row, and a plus when the text is refused or a minus when it
   passes), and oracle.txt is the output of quire's program on the corpus. *)

(* The end of the digits that start at i *)
fun _digits_end {l:agz}{n:pos}{limit:nat | limit <= n}{i:nat | i <= limit} .<limit - i>.
  (bytes: !$A.borrow(byte, l, n), limit: int limit, i: int i): [j:nat | i <= j; j <= limit] int j =
  if i >= limit then i
  else let
    val c = byte2int0($A.read<byte>(bytes, i))
  in
    if c >= 48 && c <= 57 then _digits_end(bytes, limit, i + 1) else i
  end

(* The number the digits bytes[i, stop) write, added to what was read before them *)
fun _digits_value {l:agz}{n:pos}{stop:nat | stop <= n}{i:nat | i <= stop} .<stop - i>.
  (bytes: !$A.borrow(byte, l, n), stop: int stop, i: int i, before: int): int =
  if i >= stop then before
  else _digits_value(bytes, stop, i + 1, before * 10 + (byte2int0($A.read<byte>(bytes, i)) - 48))

(* The tag of the corpus line bytes[start, stop): the line of phrases.txt, the original row and
   the sign (one for a plus, zero for a minus); each is negative when the line has no tag *)
fn _tag {l:agz}{n:pos}{stop:nat | stop <= n}{start:nat | start <= stop}
  (bytes: !$A.borrow(byte, l, n), start: int start, stop: int stop): @(int, int, int) = let
  val line_end = _digits_end(bytes, stop, start)
in
  if line_end >= stop then @(~1, ~1, ~1)
  else if line_end = start then @(~1, ~1, ~1)
  else if byte2int0($A.read<byte>(bytes, line_end)) != 58 then @(~1, ~1, ~1)
  else let
    val row_end = _digits_end(bytes, stop, line_end + 1)
  in
    if row_end >= stop then @(~1, ~1, ~1)
    else if row_end = line_end + 1 then @(~1, ~1, ~1)
    else let
      val sign_byte = byte2int0($A.read<byte>(bytes, row_end))
      val sign = (if sign_byte = 43 then 1 else if sign_byte = 45 then 0 else ~1): int
    in
      @(_digits_value(bytes, line_end, start, 0), _digits_value(bytes, row_end, line_end + 1, 0), sign)
    end
  end
end

(* Where the text of the corpus line bytes[start, stop) starts, after its tag and a blank *)
fn _text_start {l:agz}{n:pos}{stop:nat | stop <= n}{start:nat | start <= stop}
  (bytes: !$A.borrow(byte, l, n), start: int start, stop: int stop): [t:nat | start <= t; t <= stop] int t = let
  val line_end = _digits_end(bytes, stop, start)
in
  if line_end >= stop then stop
  else let
    val row_end = _digits_end(bytes, stop, line_end + 1)
  in
    if row_end + 2 <= stop then row_end + 2 else stop
  end
end

(* Whether the oracle's output (lines "text:N: row R: ...") names the line of the corpus
   by its number and, when the row is not negative, with that row *)
fun _oracle_has {l:agz}{n:pos | n <= 524288}{used:nat | used <= n}{start:nat | start <= used} .<used - start>.
  (oracle: !$A.borrow(byte, l, n), used: int used, start: int start, line_number: int, row: int): bool = let
  val raw = find_byte(oracle, used, start, 10)
  val here =
    (if raw - start < 5 then false
     else if ~span_is(oracle, start, start + 5, "text:") then false
     else let
       val number_end = _digits_end(oracle, raw, start + 5)
     in
       if number_end + 6 > raw then false
       else if ~span_is(oracle, number_end, number_end + 6, ": row ") then false
       else if _digits_value(oracle, number_end, start + 5, 0) != line_number then false
       else let
         val row_end = _digits_end(oracle, raw, number_end + 6)
       in
         row < 0 || _digits_value(oracle, row_end, number_end + 6, 0) = row
       end
     end): bool
in
  if here then true
  else if raw >= used then false
  else _oracle_has(oracle, used, raw + 1, line_number, row)
end

(* How many phrases the lint finds in text[start, stop) with the phrases of phrases[from, upto) *)
fn _found_with {tl,pl:agz}{tn,pn:pos | tn <= 524288; pn <= 524288}
  {stop:nat | stop <= tn}{start:nat | start <= stop}{upto:nat | upto <= pn}{from:nat | from <= upto}
  (text: !$A.borrow(byte, tl, tn), start: int start, stop: int stop,
   phrases: !$A.borrow(byte, pl, pn), from: int from, upto: int upto): int = let
  var body : $B.builder(0) = $B.create()
  val () = put_range(text, start, stop, body)
  val @(body_array, body_len) = $B.to_arr(body)
  var one : $B.builder(0) = $B.create()
  val () = put_range(phrases, from, upto, one)
  val @(one_array, one_len) = $B.to_arr(one)
  val @(body_frozen, body_view) = $A.freeze<byte>(body_array)
  val @(one_frozen, one_view) = $A.freeze<byte>(one_array)
  val out = $B.sized_rope_create()
  val found = phrase_findings(body_view, body_len, one_view, one_len, out)
  val () = discard_rope(out)
  val () = $A.drop<byte>(body_frozen, body_view)
  val () = $A.free<byte>($A.thaw<byte>(body_frozen))
  val () = $A.drop<byte>(one_frozen, one_view)
  val () = $A.free<byte>($A.thaw<byte>(one_frozen))
in found end

(* How many lines text[start, used) has that are not empty *)
fun _lines_read {l:agz}{n:pos}{used:nat | used <= n}{start:nat | start <= used} .<used - start>.
  (text: !$A.borrow(byte, l, n), used: int used, start: int start): int =
  if start >= used then 0
  else let
    val raw = find_byte(text, used, start, 10)
    val here = (if raw > start then 1 else 0): int
  in
    if raw >= used then here else here + _lines_read(text, used, raw + 1)
  end

(* How many lines of the copy of the original phrases are of the text kind *)
fun _rows_read {l:agz}{n:pos}{used:nat | used <= n}{start:nat | start <= used} .<used - start>.
  (tsv: !$A.borrow(byte, l, n), used: int used, start: int start): int =
  if start >= used then 0
  else let
    val raw = find_byte(tsv, used, start, 10)
    val here = (if raw - start >= 5 then (if span_is(tsv, start, start + 5, "text\t") then 1 else 0) else 0): int
  in
    if raw >= used then here else here + _rows_read(tsv, used, raw + 1)
  end

(* The plus lines of the corpus that carry the line of phrases.txt phrases_line: how many, or
   negative when one is not found by that line alone, not named by the oracle with its row, or
   of another row than the first; a miss is said *)
fun _plus_lines {cl,pl,ol:agz}{cn,pn,on:pos | cn <= 524288; pn <= 524288; on <= 524288}
  {cused:nat | cused <= cn}{start:nat | start <= cused}{oused:nat | oused <= on}
  {upto:nat | upto <= pn}{from:nat | from <= upto} .<cused - start>.
  (corpus: !$A.borrow(byte, cl, cn), cused: int cused, start: int start, line_number: int,
   phrases: !$A.borrow(byte, pl, pn), from: int from, upto: int upto, phrases_line: int,
   oracle: !$A.borrow(byte, ol, on), oused: int oused, row: int, count: int): int = let
  val raw = find_byte(corpus, cused, start, 10)
  val @(tag_line, tag_row, tag_sign) = _tag(corpus, start, raw)
  val relevant = (tag_line = phrases_line && tag_sign = 1): bool
  val found = (if relevant then _found_with(corpus, start, raw, phrases, from, upto) else 1): int
  val named = (if relevant then _oracle_has(oracle, oused, 0, line_number, tag_row) else true): bool
  val same_row = (~relevant || row < 0 || row = tag_row): bool
  val count2 = (if relevant then count + 1 else count): int
  val row2 = (if relevant && row < 0 then tag_row else row): int
in
  if found < 1 then let
    val () = println! ("miss: corpus line ", line_number, " is not found by line ", phrases_line, " of phrases.txt alone")
  in ~1 end
  else if ~named then let
    val () = println! ("miss: corpus line ", line_number, " is not named by the oracle with row ", tag_row)
  in ~1 end
  else if ~same_row then let
    val () = println! ("miss: corpus line ", line_number, " carries another row than the first plus line of line ", phrases_line)
  in ~1 end
  else if raw >= cused then count2
  else _plus_lines(corpus, cused, raw + 1, line_number + 1, phrases, from, upto, phrases_line,
    oracle, oused, row2, count2)
end

(* (a) How many lines of phrases.txt (from start) have a plus line, found by that line alone,
   named by the oracle with the line's row, all of one row *)
fun _reach_phrases {cl,pl,ol:agz}{cn,pn,on:pos | cn <= 524288; pn <= 524288; on <= 524288}
  {cused:nat | cused <= cn}{pused:nat | pused <= pn}{start:nat | start <= pused}{oused:nat | oused <= on}
  .<pused - start>.
  (corpus: !$A.borrow(byte, cl, cn), cused: int cused,
   phrases: !$A.borrow(byte, pl, pn), pused: int pused, start: int start, phrases_line: int,
   oracle: !$A.borrow(byte, ol, on), oused: int oused): int =
  if start >= pused then 0
  else let
    val raw = find_byte(phrases, pused, start, 10)
    val is_phrase = (if raw > start then byte2int0($A.read<byte>(phrases, start)) != 35 else false): bool
    val here =
      (if ~is_phrase then 0
       else let
         val count = _plus_lines(corpus, cused, 0, 1, phrases, start, raw, phrases_line, oracle, oused, ~1, 0)
       in
         if count >= 1 then 1
         else let
           val () = (if count = 0 then println! ("miss: line ", phrases_line, " of phrases.txt has no plus line in the corpus") else ())
         in 0 end
       end): int
  in
    if raw >= pused then here
    else here + _reach_phrases(corpus, cused, phrases, pused, raw + 1, phrases_line + 1, oracle, oused)
  end

(* (b) How many lines of the corpus (from start) are found by the lint just when the oracle names
   them, with the sign of the tag a plus just then *)
fun _reach_corpus {cl,pl,ol:agz}{cn,pn,on:pos | cn <= 524288; pn <= 524288; on <= 524288}
  {cused:nat | cused <= cn}{start:nat | start <= cused}{pused:nat | pused <= pn}{oused:nat | oused <= on}
  .<cused - start>.
  (corpus: !$A.borrow(byte, cl, cn), cused: int cused, start: int start, line_number: int,
   phrases: !$A.borrow(byte, pl, pn), pused: int pused,
   oracle: !$A.borrow(byte, ol, on), oused: int oused): int =
  if start >= cused then 0
  else let
    val raw = find_byte(corpus, cused, start, 10)
    val @(tag_line, tag_row, tag_sign) = _tag(corpus, start, raw)
    val found = _found_with(corpus, start, raw, phrases, 0, pused)
    val named = _oracle_has(oracle, oused, 0, line_number, ~1)
    val agree = (if named then (found >= 1 && tag_sign = 1) else (found <= 0 && tag_sign = 0)): bool
    val here =
      (if raw = start then 0
       else if agree then 1
       else let
         val named_flag = (if named then 1 else 0): int
         val () = println! ("miss: corpus line ", line_number, " is found ", found, " times by the lint, is named by the oracle ", named_flag, ", sign ", tag_sign)
       in 0 end): int
  in
    if raw >= cused then here
    else here + _reach_corpus(corpus, cused, raw + 1, line_number + 1, phrases, pused, oracle, oused)
  end

(* Whether the corpus (from start) has a line of the row with the sign; with a text span, a plus
   line of the row whose text is that span of the copy *)
fun _corpus_has {cl,tl:agz}{cn,tn:pos | cn <= 524288; tn <= 524288}
  {cused:nat | cused <= cn}{start:nat | start <= cused}{ex_stop:nat | ex_stop <= tn}{ex_start:nat | ex_start <= ex_stop}
  .<cused - start>.
  (corpus: !$A.borrow(byte, cl, cn), cused: int cused, start: int start, row: int, sign: int,
   tsv: !$A.borrow(byte, tl, tn), ex_start: int ex_start, ex_stop: int ex_stop, with_text: bool): bool = let
  val raw = find_byte(corpus, cused, start, 10)
  val @(tag_line, tag_row, tag_sign) = _tag(corpus, start, raw)
  val here =
    (if tag_row != row || tag_sign != sign then false
     else if ~with_text then true
     else spans_equal(corpus, _text_start(corpus, start, raw), raw, tsv, ex_start, ex_stop)): bool
in
  if here then true
  else if raw >= cused then false
  else _corpus_has(corpus, cused, raw + 1, row, sign, tsv, ex_start, ex_stop, with_text)
end

(* (c) How many text rows of the copy (from start) have a plus line and a minus line in the
   corpus, and their example as a plus line of the corpus tagged with the row *)
fun _reach_rows {cl,tl:agz}{cn,tn:pos | cn <= 524288; tn <= 524288}
  {cused:nat | cused <= cn}{tused:nat | tused <= tn}{start:nat | start <= tused} .<tused - start>.
  (corpus: !$A.borrow(byte, cl, cn), cused: int cused,
   tsv: !$A.borrow(byte, tl, tn), tused: int tused, start: int start): int =
  if start >= tused then 0
  else let
    val raw = find_byte(tsv, tused, start, 10)
    val here =
      (if raw - start < 5 then 0
       else if ~span_is(tsv, start, start + 5, "text\t") then 0
       else let
         val row_start = start + 5
         val row_end = find_byte(tsv, raw, row_start, 9)
       in
         if row_end >= raw then 0
         else let
           val regex_end = find_byte(tsv, raw, row_end + 1, 9)
         in
           if regex_end >= raw then 0
           else let
             val example_end = find_byte(tsv, raw, regex_end + 1, 9)
           in
             if example_end >= raw then 0
             else let
               val row = _digits_value(tsv, row_end, row_start, 0)
               val plus = _corpus_has(corpus, cused, 0, row, 1, tsv, 0, 0, false)
               val minus = _corpus_has(corpus, cused, 0, row, 0, tsv, 0, 0, false)
               val example = _corpus_has(corpus, cused, 0, row, 1, tsv, regex_end + 1, example_end, true)
             in
               if plus && minus && example then 1
               else let
                 val () = println! ("miss: row ", row, " of the copy lacks a plus line, a minus line or its example as a plus line")
               in 0 end
             end
           end
         end
       end): int
  in
    if raw >= tused then here
    else here + _reach_rows(corpus, cused, tsv, tused, raw + 1)
  end

(* How many lines of phrases.txt (from start) are phrases: not empty and not a comment *)
fun _phrases_read {l:agz}{n:pos}{used:nat | used <= n}{start:nat | start <= used} .<used - start>.
  (phrases: !$A.borrow(byte, l, n), used: int used, start: int start): int =
  if start >= used then 0
  else let
    val raw = find_byte(phrases, used, start, 10)
    val here = (if raw > start then (if byte2int0($A.read<byte>(phrases, start)) != 35 then 1 else 0) else 0): int
  in
    if raw >= used then here else here + _phrases_read(phrases, used, raw + 1)
  end

(* The process's working directory changed to path: whether it was *)
fn _entered {path_len:nat | path_len < 4096} (path: string path_len): bool = let
  var text : $B.builder(0) = $B.create()
  val () = $B.bput(text, path)
  val @(array, _) = $B.to_arr(text)
  val @(frozen, view) = $A.freeze<byte>(array)
  val changed = $F.file_chdir(view, 524288)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in
  case+ changed of
  | ~$R.ok(_) => true
  | ~$R.err(_) => false
end

(* Whether the review check of the changes in the file (its path from tools/text-lint), run in
   the directory place (from tools/text-lint, "." for it; back is tools/text-lint from it) with
   the package repository repository (from the package's directory), gives that many findings,
   runs to the end or not (whole), and writes that text *)
fn _review_is {changes_len,place_len,back_len,repository_len,expected_len:nat | changes_len < 200;
  place_len < 200; back_len < 200; repository_len < 4096}
  (check: review_check, changes_path: string changes_len, place: string place_len,
   back: string back_len, repository: string repository_len, count: int, whole: bool,
   expected: string expected_len): bool = let
  val @(changes_ok, changes_array, changes_used) = _file(changes_path)
  var repository_text : $B.builder(0) = $B.create()
  val () = $B.bput(repository_text, repository)
  val @(repository_array, repository_used) = $B.to_arr(repository_text)
  val @(changes_frozen, changes_view) = $A.freeze<byte>(changes_array)
  val @(repository_frozen, repository_view) = $A.freeze<byte>(repository_array)
  val entered = _entered(place)
  val out = $B.sized_rope_create()
  val @(found, ran) = review(check, changes_view, changes_used, repository_view, 0, repository_used, out)
  val left = _entered(back)
  val () = $A.drop<byte>(changes_frozen, changes_view)
  val () = $A.free<byte>($A.thaw<byte>(changes_frozen))
  val () = $A.drop<byte>(repository_frozen, repository_view)
  val () = $A.free<byte>($A.thaw<byte>(repository_frozen))
  val same = _rope_is(out, expected)
  val () = if ~same then println! ("the review of ", changes_path, " is not: ", expected) else ()
  val () = if found <> count then println! ("the review of ", changes_path, " found ", found) else ()
in changes_ok && entered && left && found = count && ran = whole && same end

(* Whether the line of the finding about tests/x.bats is the text *)
fn _finding_is {expected_len:nat} (finding: finding, expected: string expected_len): bool = let
  val @(place_array, place_len) = _text("tests/x.bats")
  val @(place_frozen, place_view) = $A.freeze<byte>(place_array)
  val line = $B.sized_rope_create()
  val () = put_finding(line, place_view, 0, place_len, finding)
  val () = $A.drop<byte>(place_frozen, place_view)
  val () = $A.free<byte>($A.thaw<byte>(place_frozen))
  val same = _rope_is(line, expected)
  val () = if ~same then println! ("the finding is not: ", expected) else ()
in same end

(* A copy of the definition at tests/y.bats:7, found at line 3 *)
fn _copied_finding (): finding = let
  val @(other_array, other_len) = _text("tests/y.bats")
in Copied_definition(3, other_array, other_len, 7) end

(* The path (from tools/text-lint) as an array of the builder's size, a zero after it *)
fn _path_of {path_len:nat | path_len < 200} (path: string path_len)
  : @([m:agz] $A.arr(byte, m, $B.BUILDER_CAP), int path_len) = let
  var text : $B.builder(0) = $B.create()
  val () = $B.bput(text, path)
  val @(array, used) = $B.to_arr(text)
in @(array, used) end

(* Whether nothing is at the path after it is removed with all it holds *)
fn _removed {path_len:nat | path_len < 200} (path: string path_len): bool = let
  val @(array, _) = _path_of(path)
  val @(frozen, view) = $A.freeze<byte>(array)
  val removed = $F.file_remove_tree(view, 524288)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in
  case+ removed of
  | ~$F.TreeRemoved(_) => true
  | ~$F.TreeAbsent() => true
  | ~$F.TreeRefused(_) => false
  | ~$F.TreeFailed(_) => false
  | ~$F.TreeLeftMounts(_, _) => false
  | ~$F.TreeLeftSome(_, _, _, _) => false
end

(* Whether the directory at the path and those before it were made *)
fn _made {path_len:nat | path_len < 200} (path: string path_len): bool = let
  val @(array, _) = _path_of(path)
  val @(frozen, view) = $A.freeze<byte>(array)
  val made = $F.file_make_directories(view, 524288, 493)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in
  case+ made of
  | ~$F.DirectoriesCreated(_) => true
  | ~$F.DirectoryExisted() => true
  | ~$F.MakeDirectoriesFailed(_) => false
end

(* Whether the text was written to a new file at the path *)
fn _written {path_len:nat | path_len < 200} (path: string path_len, text: $B.sized_rope): bool = let
  var name : $B.builder(0) = $B.create()
  val () = $B.bput(name, path)
  val @(array, used) = $B.to_arr(name)
  val @(frozen, view) = $A.freeze<byte>(array)
  val written = write_rope_new_file(view, used, text)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in written end

(* A rope of the literal *)
fn _rope_of {text_len:nat} (text: string text_len): $B.sized_rope = let
  val rope = $B.sized_rope_create()
  val () = $B.sized_rope_bput(rope, text)
in rope end

(* count bytes x appended to the rope *)
fun _put_bytes {count:nat} .<count>. (rope: !$B.sized_rope, count: int count): void =
  if count <= 0 then () else let val () = $B.sized_rope_put(rope, 120) in _put_bytes(rope, count - 1) end

(* build/review-huge/src/huge.bats: a comment of 524289 bytes, one more than text-lint reads *)
fn _huge_made (): bool = let
  val rope = _rope_of("(*")
  val () = _put_bytes(rope, 524285)
  val () = $B.sized_rope_bput(rope, "*)")
  val ready = _removed("build/review-huge") && _made("build/review-huge/src")
in
  if ready then _written("build/review-huge/src/huge.bats", rope)
  else let val () = discard_rope(rope) in false end
end

(* The file at from copied to the new file at to: whether it was read and written *)
fn _copied {from_len,to_len:nat | from_len < 200; to_len < 200} (from: string from_len, to: string to_len): bool = let
  val @(read, array, used) = _file(from)
  val @(frozen, view) = $A.freeze<byte>(array)
  val rope = $B.sized_rope_create()
  val () = $B.sized_rope_copy(rope, view, 0, used)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in
  if read then _written(to, rope)
  else let val () = discard_rope(rope) in false end
end

(* The package copy (under build/) made fresh from a tracked fixture of tests/review: its
   directory removed, source_directory made, and its bats.toml, bats.lock and source file copied
   from the fixture's. The mutants tests change the copy, never the fixture, and make it again
   first: a run that ends while an arm is changed (a mutant's stop in text-lint's own mutation
   code, exit 97, or a kill) leaves only the copy changed, never a file git tracks, which every
   later run would otherwise test (#940, keyword: text-lint review) *)
fn _fresh {copy_len,directory_len,a_len,b_len,c_len,d_len,e_len,f_len:nat | copy_len < 200;
  directory_len < 200; a_len < 200; b_len < 200; c_len < 200; d_len < 200; e_len < 200; f_len < 200}
  (copy: string copy_len, source_directory: string directory_len,
   toml_from: string a_len, toml_to: string b_len, lock_from: string c_len, lock_to: string d_len,
   source_from: string e_len, source_to: string f_len): bool =
  _removed(copy) && _made(source_directory) && _copied(toml_from, toml_to) && _copied(lock_from, lock_to)
  && _copied(source_from, source_to)

(* build/review-sample, a fresh copy of tests/review/sample *)
fn _sample_fresh (): bool =
  _fresh("build/review-sample", "build/review-sample/src",
    "tests/review/sample/bats.toml", "build/review-sample/bats.toml",
    "tests/review/sample/bats.lock", "build/review-sample/bats.lock",
    "tests/review/sample/src/lib.bats", "build/review-sample/src/lib.bats")

(* build/review-removed: a package whose tests/dynamic/run.sh is rm, which the steps run with the
   repository given, src/lib.bats: the run with no change removes the file the change is then
   written over *)
fn _removed_made (): bool = let
  val @(target_array, _) = _path_of("/bin/rm")
  val @(target_frozen, target_view) = $A.freeze<byte>(target_array)
  val @(link_array, _) = _path_of("build/review-removed/tests/dynamic/run.sh")
  val @(link_frozen, link_view) = $A.freeze<byte>(link_array)
  val made = _removed("build/review-removed") && _made("build/review-removed/src")
    && _made("build/review-removed/tests/dynamic")
    && _written("build/review-removed/bats.toml",
      _rope_of("[package]\nname = \"review-removed\"\nkind = \"lib\"\nunsafe = false\n\n[dependencies]\n"))
    && _written("build/review-removed/bats.lock", $B.sized_rope_create())
    && _written("build/review-removed/src/lib.bats",
      _rope_of("#include \"share/atspre_staload.hats\"\n\n#pub datatype shade = Light | Dark\n\n#pub fn shade_of (s: shade): int\n\nimplement shade_of (s) =\n  case+ s of\n  | Light() => 1\n  | Dark() => 2\n"))
  val linked =
    (if made then
       (case+ $F.file_symlink(target_view, 524288, link_view, 524288) of
        | ~$F.SymlinkMade() => true
        | ~$F.SymlinkFailed(_) => false)
     else false): bool
  val () = $A.drop<byte>(target_frozen, target_view)
  val () = $A.free<byte>($A.thaw<byte>(target_frozen))
  val () = $A.drop<byte>(link_frozen, link_view)
  val () = $A.free<byte>($A.thaw<byte>(link_frozen))
in linked end

(* The verdict as a number: 0 passed, 1 failed, 2 not judged *)
fn _verdict_number (judged: verdict): int =
  case+ judged of
  | Passed() => 0
  | Failed() => 1
  | Not_judged() => 2

(* Whether verdict_of judges the end of a run of bats as the number (_verdict_number) and says
   the text (nothing for an end it judges) *)
fn _verdict_is {expected_len:nat} (ending: run_end, number: int, expected: string expected_len): bool = let
  val said = $B.sized_rope_create()
  val judged = _verdict_number(verdict_of("bats", ending, said))
  val same = _rope_is(said, expected)
  val () = if ~same then println! ("verdict_of does not say: ", expected) else ()
in judged = number && same end

$UNITTEST.run begin

(* the bodies that pass: no finding *)
fn test_passing_bodies_have_no_finding (): bool =
  _fixture_is("tests/bodies/pass-fixes.md", _head(), _test_phrases(), 0, "")
  && _fixture_is("tests/bodies/pass-fixes-other-repository.md", _head(), _test_phrases(), 0, "")
  && _fixture_is("tests/bodies/pass-robot-footer.md", _head(), _test_phrases(), 0, "")
  && _fixture_is("tests/bodies/pass-crlf.md", _head(), _test_phrases(), 0, "")
  && _fixture_is("tests/bodies/pass-session-url-line.md", _head(), _test_phrases(), 0, "")
  && _fixture_is("tests/bodies/pass-session-url-footer.md", _head(), _test_phrases(), 0, "")

(* first-line: Refs for Fixes, in either spelling of the ticket *)
fn test_refs_instead_of_fixes_is_refused (): bool =
  _fixture_is("tests/bodies/fail-refs.md", _head(), _test_phrases(), 1,
    "PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\n")
  && _fixture_is("tests/bodies/fail-refs-other-repository.md", _head(), _test_phrases(), 1,
    "PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\n")

(* one-ticket: a second ticket *)
fn test_two_tickets_are_refused (): bool =
  _fixture_is("tests/bodies/fail-two-tickets.md", _head(), _test_phrases(), 1,
    "PR body: Fixes names more than one ticket; one ticket, one PR, and a dependency is its own ticket and PR (one-ticket)\n")

(* head: no Head line, and a Head line that is not the head *)
fn test_head_line_is_there_and_is_the_head (): bool =
  _fixture_is("tests/bodies/fail-no-head.md", _head(), _test_phrases(), 1,
    "PR body: no line Head: <the commit SHA>; the body names the head it describes (head)\n")
  && _fixture_is("tests/bodies/fail-head-differs.md", _head(), _test_phrases(), 1,
    "PR body: it describes head fedcba9876543210fedcba9876543210fedcba98 but the head is 0123456789abcdef0123456789abcdef01234567; rewrite the body for the head (head)\n")
  && _fixture_is("tests/bodies/pass-fixes.md", "fedcba9876543210fedcba9876543210fedcba98", _test_phrases(), 1,
    "PR body: it describes head 0123456789abcdef0123456789abcdef01234567 but the head is fedcba9876543210fedcba9876543210fedcba98; rewrite the body for the head (head)\n")

(* evidence: the Evidence heading and a block of a command with its output *)
fn test_evidence_has_a_heading_and_a_command_block (): bool =
  _fixture_is("tests/bodies/fail-no-evidence.md", _head(), _test_phrases(), 1,
    "PR body: no Evidence heading; every claim has its command and raw output (evidence)\n")
  && _fixture_is("tests/bodies/fail-no-command-block.md", _head(), _test_phrases(), 1,
    "PR body: no fenced block that starts with $ <command> and holds its raw output (evidence)\n")

(* #615: a footer is not text-lint's business: a body with no footer, one footer, a footer with the
   session URL or two footers has no finding, in text_lint body (the fixtures) *)
fn test_footer_is_not_checked (): bool =
  _fixture_is("tests/bodies/pass-no-footer.md", _head(), _test_phrases(), 0, "")
  && _fixture_is("tests/bodies/pass-fixes.md", _head(), _test_phrases(), 0, "")
  && _fixture_is("tests/bodies/pass-session-url-footer.md", _head(), _test_phrases(), 0, "")
  && _fixture_is("tests/bodies/pass-two-footers.md", _head(), _test_phrases(), 0, "")

(* phrases: a phrase of a phrases file is refused with its place, label and reason, a body
   without it passes, and a line of another form is a finding of its own *)
fn test_phrases_of_the_file_are_refused (): bool =
  _fixture_is("tests/bodies/fail-phrase.md", _head(), _test_phrases(), 1,
    "PR body:12: example: a refused phrase (tools/text-lint/phrases.txt line 2): Do not write it.\n")
  && _fixture_is("tests/bodies/fail-phrase.md", _head(), "tests/bodies/none.txt", 0, "")
  && _fixture_is("tests/bodies/pass-fixes.md", _head(), "phrases.txt", 0, "")
  && (_hits("a\tb\n", "b") = 1)
  && (_hits("# a comment\n\n", "b") = 0)

(* phrases: the patterns of the phrases that were regular expressions, each kind with its fixture
   body, found at the line of the body they are on, with the label of the file's line *)
fn test_regular_expression_phrases_have_fixtures (): bool =
  _fixture_starts("tests/bodies/fail-phrase-narrowing.md", "PR body:5: narrowing: a refused phrase")
  && _fixture_starts("tests/bodies/fail-phrase-refs.md", "PR body:5: refs: a refused phrase")
  && _fixture_starts("tests/bodies/fail-phrase-half-done.md", "PR body:5: half-done: a refused phrase")
  && _fixture_starts("tests/bodies/fail-phrase-rerun.md", "PR body:5: rerun: a refused phrase")
  && _fixture_starts("tests/bodies/fail-phrase-unverified.md", "PR body:5: unverified: a refused phrase")
  && _fixture_starts("tests/bodies/fail-phrase-waiting.md", "PR body:5: waiting: a refused phrase")
  && _fixture_starts("tests/bodies/fail-phrase-alternative.md", "PR body:5: alternative: a refused phrase")
  && _fixture_starts("tests/bodies/fail-phrase-waiting-go.md", "PR body:5: waiting-go: a refused phrase")

(* phrases: the example of every line of the phrases file is found by that line alone *)
fn test_every_example_is_found_by_its_line (): bool = let
  val @(ok, array, used) = _file("phrases.txt")
  val @(frozen, view) = $A.freeze<byte>(array)
  val every = ok && _examples(view, used, 0)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in every end

(* phrases: the pattern language: the word edge, the quantifiers, the classes, the backtracking,
   the case *)
fn test_pattern_language (): bool =
  (_hits("l\t\\bfrank\\b\te\tr\n", "a frank man") = 1)
  && (_hits("l\t\\bfrank\\b\te\tr\n", "frankfurt") = 0)
  && (_hits("l\thonest\te\tr\n", "so dishonest") = 1)
  && (_hits("l\thonest\te\tr\n", "HONEST") = 1)
  && (_hits("l\ta?b\te\tr\n", "b") = 1)
  && (_hits("l\tab+c\te\tr\n", "abbbc") = 1)
  && (_hits("l\tab+c\te\tr\n", "ac") = 0)
  && (_hits("l\tab*c\te\tr\n", "ac") = 1)
  && (_hits("l\tx[ab]y\te\tr\n", "xay") = 1)
  && (_hits("l\tx[ab]y\te\tr\n", "xcy") = 0)
  && (_hits("l\tx[^ab]y\te\tr\n", "xcy") = 1)
  && (_hits("l\tx[^ab]y\te\tr\n", "xay") = 0)
  && (_hits("l\tx[^>\\s]*y\te\tr\n", "xaby") = 1)
  && (_hits("l\tx[^>\\s]*y\te\tr\n", "x>y") = 0)
  && (_hits("l\tx\\sy\te\tr\n", "x y") = 1)
  && (_hits("l\t\\d+x\te\tr\n", "12x") = 1)
  && (_hits("l\ta+ab\te\tr\n", "aaab") = 1)
  && (_hits("l\tgo\"?\\b\te\tr\n", "the \"go\"") = 1)
  && (_hits("l\ta.c\te\tr\n", "a.c") = 1)
  && (_hits("l\ta\\.c\te\tr\n", "abc") = 0)

(* phrases: some patterns spell a letter as a class; the words are built here from pieces *)
fn test_class_spelled_patterns (): bool =
  (_real_hits("it is par", "tly done") = 1)
  && (_real_hits("par", "tially done") = 1)
  && (_real_hits("a ", "party") = 0)

(* an empty body fails every check but one-ticket *)
fn test_empty_body_fails_each_row (): bool =
  _fixture_is("tests/bodies/fail-empty.md", _head(), _test_phrases(), 3,
    "PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\nPR body: no line Head: <the commit SHA>; the body names the head it describes (head)\nPR body: no Evidence heading; every claim has its command and raw output (evidence)\n")

(* the edges of first-line: blank lines before, any case, the word edge, the digits *)
fn test_first_line_edges (): bool =
  _body_is("\n\nFixes #1\n", 2, "PR body: no line Head: <the commit SHA>; the body names the head it describes (head)\nPR body: no Evidence heading; every claim has its command and raw output (evidence)\n")
  && _body_is("fixes #12\n", 2, "PR body: no line Head: <the commit SHA>; the body names the head it describes (head)\nPR body: no Evidence heading; every claim has its command and raw output (evidence)\n")
  && _body_is("Fixes #\n", 3, "PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\nPR body: no line Head: <the commit SHA>; the body names the head it describes (head)\nPR body: no Evidence heading; every claim has its command and raw output (evidence)\n")
  && _body_is("Fix #1\n", 3, "PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\nPR body: no line Head: <the commit SHA>; the body names the head it describes (head)\nPR body: no Evidence heading; every claim has its command and raw output (evidence)\n")

(* one-ticket: the same ticket named again, in either case, is one ticket; Refixes is not Fixes *)
fn test_same_ticket_twice_is_one_ticket (): bool =
  _body_is("Fixes #1\nand fixes #1 again, and Refixes #2\n", 2, "PR body: no line Head: <the commit SHA>; the body names the head it describes (head)\nPR body: no Evidence heading; every claim has its command and raw output (evidence)\n")
  && _body_is("Fixes a/b#1\nFixes A/B#1\n", 2, "PR body: no line Head: <the commit SHA>; the body names the head it describes (head)\nPR body: no Evidence heading; every claim has its command and raw output (evidence)\n")
  && _body_is("Fixes a/b#1\nFixes a/b#2\n", 3, "PR body: Fixes names more than one ticket; one ticket, one PR, and a dependency is its own ticket and PR (one-ticket)\nPR body: no line Head: <the commit SHA>; the body names the head it describes (head)\nPR body: no Evidence heading; every claim has its command and raw output (evidence)\n")

(* head: a longer run of digits is not a head; trailing blanks are fine; the last Head line counts *)
fn test_head_line_edges (): bool =
  _body_is("Fixes #1\nHead: 0123456789abcdef0123456789abcdef012345670\n", 2, "PR body: no line Head: <the commit SHA>; the body names the head it describes (head)\nPR body: no Evidence heading; every claim has its command and raw output (evidence)\n")
  && _body_is("Fixes #1\nHead: 0123456789abcdef0123456789abcdef01234567   \n", 1, "PR body: no Evidence heading; every claim has its command and raw output (evidence)\n")
  && _body_is("Fixes #1\nHead: fedcba9876543210fedcba9876543210fedcba98\nHead: 0123456789abcdef0123456789abcdef01234567\n", 1, "PR body: no Evidence heading; every claim has its command and raw output (evidence)\n")

(* evidence: the heading is any level, Evidence at a word edge; a tilde fence works *)
fn test_evidence_edges (): bool =
  _body_is("Fixes #1\n#evidence\n~~~\n$ x\n~~~\n", 1, "PR body: no line Head: <the commit SHA>; the body names the head it describes (head)\n")
  && _body_is("Fixes #1\n## Evidenced\n", 2, "PR body: no line Head: <the commit SHA>; the body names the head it describes (head)\nPR body: no Evidence heading; every claim has its command and raw output (evidence)\n")

(* the events: the findings printed, the status posted *)
fn test_events (): bool =
  _event_is("tests/events/pass.json", 0, "",
    "{\"state\":\"success\",\"context\":\"text-lint\",\"description\":\"the PR body is in form\",\"target_url\":\"https://github.com/o/r/actions/runs/1\"}\n")
  && _event_is("tests/events/fail-refs.json", 0,
    "PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\n",
    "{\"state\":\"failure\",\"context\":\"text-lint\",\"description\":\"PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\",\"target_url\":\"https://github.com/o/r/actions/runs/1\"}\n")
  && _event_is("tests/events/exempt-relock.json", 0, "",
    "{\"state\":\"success\",\"context\":\"text-lint\",\"description\":\"exempt: a bot, a relock branch or a publish branch\",\"target_url\":\"https://github.com/o/r/actions/runs/1\"}\n")
  && _event_is("tests/events/exempt-bot.json", 0, "",
    "{\"state\":\"success\",\"context\":\"text-lint\",\"description\":\"exempt: a bot, a relock branch or a publish branch\",\"target_url\":\"https://github.com/o/r/actions/runs/1\"}\n")
  && _event_is("tests/events/exempt-publish.json", 0, "",
    "{\"state\":\"success\",\"context\":\"text-lint\",\"description\":\"exempt: a bot, a relock branch or a publish branch\",\"target_url\":\"https://github.com/o/r/actions/runs/1\"}\n")
  && _event_is("tests/events/fail-publish-lookalike.json", 0,
    "PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\nPR body: no line Head: <the commit SHA>; the body names the head it describes (head)\nPR body: no Evidence heading; every claim has its command and raw output (evidence)\n",
    "{\"state\":\"failure\",\"context\":\"text-lint\",\"description\":\"PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\",\"target_url\":\"https://github.com/o/r/actions/runs/1\"}\n")
  && _event_is("tests/events/fail-head-moved.json", 0,
    "PR body: it describes head 0123456789abcdef0123456789abcdef01234567 but the head is ffffffffffffffffffffffffffffffffffffffff; rewrite the body for the head (head)\n",
    "{\"state\":\"failure\",\"context\":\"text-lint\",\"description\":\"PR body: it describes head 0123456789abcdef0123456789abcdef01234567 but the head is ffffffffffffffffffffffffffffffffffffffff; rewrite the bo\",\"target_url\":\"https://github.com/o/r/actions/runs/1\"}\n")

(* Done-when 1 of #559: the harness's session URL is ignored by every check, so a body with several
   findings (first-line, one-ticket, head, evidence) has the very same findings with the
   URL line at the start, in the middle and at the end, with the session suffix on the footer
   links, and with all of them *)
fn test_session_url_changes_no_finding_of_a_bad_body (): bool =
  _body_is("Refs #1\nFixes #2\nFixes #3\n\nHead: fedcba9876543210fedcba9876543210fedcba98\n\n## Evidence\n\n```\nno command here\n```\n\n---\n_Generated by [Claude Code](https://claude.ai/code)_\n_Generated by [Claude Code](https://claude.ai/code)_\n", 4, "PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\nPR body: Fixes names more than one ticket; one ticket, one PR, and a dependency is its own ticket and PR (one-ticket)\nPR body: it describes head fedcba9876543210fedcba9876543210fedcba98 but the head is 0123456789abcdef0123456789abcdef01234567; rewrite the body for the head (head)\nPR body: no fenced block that starts with $ <command> and holds its raw output (evidence)\n")
  && _body_is("Refs #1\nFixes #2\nFixes #3\n\nHead: fedcba9876543210fedcba9876543210fedcba98\n\nhttps://claude.ai/code/session_019S9ERgGHxM2KKvV9YNQ7ek\n## Evidence\n\n```\nno command here\n```\n\n---\n_Generated by [Claude Code](https://claude.ai/code)_\n_Generated by [Claude Code](https://claude.ai/code)_\n", 4, "PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\nPR body: Fixes names more than one ticket; one ticket, one PR, and a dependency is its own ticket and PR (one-ticket)\nPR body: it describes head fedcba9876543210fedcba9876543210fedcba98 but the head is 0123456789abcdef0123456789abcdef01234567; rewrite the body for the head (head)\nPR body: no fenced block that starts with $ <command> and holds its raw output (evidence)\n")
  && _body_is("Refs #1\nFixes #2\nFixes #3\n\nHead: fedcba9876543210fedcba9876543210fedcba98\n\nhttps://claude.ai/code/session_019S9ERgGHxM2KKvV9YNQ7ek\n\n## Evidence\n\n```\nno command here\n```\n\n---\n_Generated by [Claude Code](https://claude.ai/code)_\n_Generated by [Claude Code](https://claude.ai/code)_\n", 4, "PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\nPR body: Fixes names more than one ticket; one ticket, one PR, and a dependency is its own ticket and PR (one-ticket)\nPR body: it describes head fedcba9876543210fedcba9876543210fedcba98 but the head is 0123456789abcdef0123456789abcdef01234567; rewrite the body for the head (head)\nPR body: no fenced block that starts with $ <command> and holds its raw output (evidence)\n")
  && _body_is("Refs #1\nFixes #2\nFixes #3\n\nHead: fedcba9876543210fedcba9876543210fedcba98\n\n## Evidence\n\n```\nno command here\n```\n\n---\n_Generated by [Claude Code](https://claude.ai/code)_\n_Generated by [Claude Code](https://claude.ai/code)_\n\nhttps://claude.ai/code/session_019S9ERgGHxM2KKvV9YNQ7ek\n", 4, "PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\nPR body: Fixes names more than one ticket; one ticket, one PR, and a dependency is its own ticket and PR (one-ticket)\nPR body: it describes head fedcba9876543210fedcba9876543210fedcba98 but the head is 0123456789abcdef0123456789abcdef01234567; rewrite the body for the head (head)\nPR body: no fenced block that starts with $ <command> and holds its raw output (evidence)\n")
  && _body_is("Refs #1\nFixes #2\nFixes #3\n\nHead: fedcba9876543210fedcba9876543210fedcba98\n\n## Evidence\n\n```\nno command here\n```\n\n---\n_Generated by [Claude Code](https://claude.ai/code/session_019S9ERgGHxM2KKvV9YNQ7ek)_\n_Generated by [Claude Code](https://claude.ai/code/session_019S9ERgGHxM2KKvV9YNQ7ek)_\n", 4, "PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\nPR body: Fixes names more than one ticket; one ticket, one PR, and a dependency is its own ticket and PR (one-ticket)\nPR body: it describes head fedcba9876543210fedcba9876543210fedcba98 but the head is 0123456789abcdef0123456789abcdef01234567; rewrite the body for the head (head)\nPR body: no fenced block that starts with $ <command> and holds its raw output (evidence)\n")
  && _body_is("Refs #1\nFixes #2\nFixes #3\n\nHead: fedcba9876543210fedcba9876543210fedcba98\n\nhttps://claude.ai/code/session_019S9ERgGHxM2KKvV9YNQ7ek\nhttps://claude.ai/code/session_019S9ERgGHxM2KKvV9YNQ7ek\n\n## Evidence\n\n```\nno command here\n```\n\n---\n_Generated by [Claude Code](https://claude.ai/code/session_019S9ERgGHxM2KKvV9YNQ7ek)_\n_Generated by [Claude Code](https://claude.ai/code/session_019S9ERgGHxM2KKvV9YNQ7ek)_\n\nhttps://claude.ai/code/session_019S9ERgGHxM2KKvV9YNQ7ek\n", 4, "PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\nPR body: Fixes names more than one ticket; one ticket, one PR, and a dependency is its own ticket and PR (one-ticket)\nPR body: it describes head fedcba9876543210fedcba9876543210fedcba98 but the head is 0123456789abcdef0123456789abcdef01234567; rewrite the body for the head (head)\nPR body: no fenced block that starts with $ <command> and holds its raw output (evidence)\n")

(* the phrases check: the same finding, at its place, with the URL line after it and before it (the
   line is then the body's true line), and with the session suffix on the footer link *)
fn test_session_url_changes_no_phrase_finding (): bool =
  _fixture_is("tests/bodies/fail-phrase-session-url-end.md", _head(), _test_phrases(), 1,
    "PR body:12: example: a refused phrase (tools/text-lint/phrases.txt line 2): Do not write it.\n")
  && _fixture_is("tests/bodies/fail-phrase-session-url-middle.md", _head(), _test_phrases(), 1,
    "PR body:14: example: a refused phrase (tools/text-lint/phrases.txt line 2): Do not write it.\n")
  && _fixture_is("tests/bodies/fail-phrase-session-url-footer.md", _head(), _test_phrases(), 1,
    "PR body:12: example: a refused phrase (tools/text-lint/phrases.txt line 2): Do not write it.\n")

(* text_lint event: a body with the session URL has the findings and the status of the one without *)
fn test_session_url_changes_nothing_in_an_event (): bool =
  _event_is("tests/events/pass-session-url.json", 0, "",
    "{\"state\":\"success\",\"context\":\"text-lint\",\"description\":\"the PR body is in form\",\"target_url\":\"https://github.com/o/r/actions/runs/1\"}\n")
  && _event_is("tests/events/fail-refs-session-url.json", 0,
    "PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\n",
    "{\"state\":\"failure\",\"context\":\"text-lint\",\"description\":\"PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\",\"target_url\":\"https://github.com/o/r/actions/runs/1\"}\n")

(* #615: in text_lint event too, a body with no footer, one footer, a session-URL footer or two
   footers has no finding and the status of a body in form *)
fn test_footer_is_not_checked_in_an_event (): bool =
  _event_is("tests/events/pass-no-footer.json", 0, "",
    "{\"state\":\"success\",\"context\":\"text-lint\",\"description\":\"the PR body is in form\",\"target_url\":\"https://github.com/o/r/actions/runs/1\"}\n")
  && _event_is("tests/events/pass.json", 0, "",
    "{\"state\":\"success\",\"context\":\"text-lint\",\"description\":\"the PR body is in form\",\"target_url\":\"https://github.com/o/r/actions/runs/1\"}\n")
  && _event_is("tests/events/pass-session-url.json", 0, "",
    "{\"state\":\"success\",\"context\":\"text-lint\",\"description\":\"the PR body is in form\",\"target_url\":\"https://github.com/o/r/actions/runs/1\"}\n")
  && _event_is("tests/events/pass-two-footers.json", 0, "",
    "{\"state\":\"success\",\"context\":\"text-lint\",\"description\":\"the PR body is in form\",\"target_url\":\"https://github.com/o/r/actions/runs/1\"}\n")

(* an event that is not a pull request event, or is not JSON, is refused: no status *)
fn test_refused_events (): bool =
  _event_is("tests/events/not-an-event.json", 1, "", "")
  && _event_is("tests/events/not-json.json", 1, "", "")

(* the exemption: a relock branch and a bot, nothing else *)
fn test_exemption_is_a_relock_branch_or_a_bot (): bool =
  _exempt_is("relock/2026-10-26", "moshez")
  && _exempt_is("work", "dependabot[bot]")
  && _exempt_is("publish/pwa_2026.11.23.80649", "moshez")
  && ~_exempt_is("publish", "moshez")
  && ~_exempt_is("publishing/x", "moshez")
  && ~_exempt_is("not-publish/x", "moshez")
  && ~_exempt_is("Publish/x", "moshez")
  && ~_exempt_is("work", "moshez")
  && ~_exempt_is("relock", "moshez")
  && ~_exempt_is("not-relock/x", "bot")
  && ~_exempt_is("", "")


(* phrases: the lines of phrases.txt are the rows of the original: each line has plus lines in the
   corpus that it finds alone and the oracle names with its row, the lint and the oracle agree on
   every line of the corpus, and every text row of the copy has its plus line, its minus line and
   its example; each of them says what it reached against what it read *)
fn test_phrases_equal_the_original (): bool = let
  val @(phrases_ok, phrases_array, phrases_used) = _file("phrases.txt")
  val @(corpus_ok, corpus_array, corpus_used) = _file("tests/original/corpus.txt")
  val @(oracle_ok, oracle_array, oracle_used) = _file("tests/original/oracle.txt")
  val @(tsv_ok, tsv_array, tsv_used) = _file("tests/original/phrases.tsv")
  val @(phrases_frozen, phrases_view) = $A.freeze<byte>(phrases_array)
  val @(corpus_frozen, corpus_view) = $A.freeze<byte>(corpus_array)
  val @(oracle_frozen, oracle_view) = $A.freeze<byte>(oracle_array)
  val @(tsv_frozen, tsv_view) = $A.freeze<byte>(tsv_array)
  val phrases_read = _phrases_read(phrases_view, phrases_used, 0)
  val phrases_reached = _reach_phrases(corpus_view, corpus_used, phrases_view, phrases_used, 0, 1, oracle_view, oracle_used)
  val () = println! ("lines of phrases.txt reached: ", phrases_reached, " of ", phrases_read)
  val corpus_read = _lines_read(corpus_view, corpus_used, 0)
  val corpus_reached = _reach_corpus(corpus_view, corpus_used, 0, 1, phrases_view, phrases_used, oracle_view, oracle_used)
  val () = println! ("lines of the corpus compared with the oracle: ", corpus_reached, " of ", corpus_read)
  val rows_read = _rows_read(tsv_view, tsv_used, 0)
  val rows_reached = _reach_rows(corpus_view, corpus_used, tsv_view, tsv_used, 0)
  val () = println! ("text rows of the copy reached: ", rows_reached, " of ", rows_read)
  val () = $A.drop<byte>(phrases_frozen, phrases_view)
  val () = $A.free<byte>($A.thaw<byte>(phrases_frozen))
  val () = $A.drop<byte>(corpus_frozen, corpus_view)
  val () = $A.free<byte>($A.thaw<byte>(corpus_frozen))
  val () = $A.drop<byte>(oracle_frozen, oracle_view)
  val () = $A.free<byte>($A.thaw<byte>(oracle_frozen))
  val () = $A.drop<byte>(tsv_frozen, tsv_view)
  val () = $A.free<byte>($A.thaw<byte>(tsv_frozen))
in
  phrases_ok && corpus_ok && oracle_ok && tsv_ok
  && phrases_read > 0 && phrases_reached = phrases_read
  && corpus_read > 0 && corpus_reached = corpus_read
  && rows_read > 0 && rows_reached = rows_read
end

(* #509, scratch-run. _gated_is gives lint_gated the event file's text as the body (the URL
   survives the quoting of JSON); the event cases below run the whole lint_event *)
fn test_gated_workflow_without_a_scratch_run_is_refused (): bool =
  _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-modified-gated.diff", 1,
    "PR body: .github/workflows/check-gated.yml runs from the default branch on its trigger pull_request_target: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-renamed-gated.diff", 1,
    "PR body: .github/workflows/check-new-name.yml runs from the default branch on its trigger workflow_run: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")

(* #819: a new workflow file (no copy on the base) that only the default branch runs has no run
   before it merges, so it needs no scratch-run: the pull request's own runs of its other files are
   the evidence. An existing gated file changed beside it still needs one, and so does a rename of
   one (above), whose old copy is on the base *)
fn test_new_gated_workflow_needs_no_scratch_run (): bool =
  _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-gated.diff", 0, "")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-gated-and-modified-gated.diff", 1,
    "PR body: .github/workflows/check-gated.yml runs from the default branch on its trigger pull_request_target: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _event_full("tests/events/gated-no-url.json", "tests/gated/changes-added-gated.diff", 0, "",
    "{\"state\":\"success\",\"context\":\"text-lint\",\"description\":\"the PR body is in form\",\"target_url\":\"https://github.com/o/r/actions/runs/1\"}\n")

(* a job URL of relock-scratch in the body is the whole row; a run URL alone and a job of
   another repository are not *)
fn test_gated_workflow_with_a_scratch_run_passes (): bool =
  _gated_is("tests/events/gated-url.json", "tests/gated/changes-modified-gated.diff", 0, "")
  && _gated_is("tests/events/gated-url.json", "tests/gated/changes-added-gated.diff", 0, "")
  && _gated_is("tests/events/gated-run-url-only.json", "tests/gated/changes-modified-gated.diff", 1,
    "PR body: .github/workflows/check-gated.yml runs from the default branch on its trigger pull_request_target: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-url-other-repository.json", "tests/gated/changes-modified-gated.diff", 1,
    "PR body: .github/workflows/check-gated.yml runs from the default branch on its trigger pull_request_target: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")

(* end to end: the status is a failure with the finding when the event's body cites no run, a
   success when it cites one, and nothing changes for a pull request that changes no workflow *)
fn test_gated_event_status (): bool =
  _event_full("tests/events/gated-no-url.json", "tests/gated/changes-modified-gated.diff", 0,
    "PR body: .github/workflows/check-gated.yml runs from the default branch on its trigger pull_request_target: cite its job URL in bats-lang/relock-scratch (scratch-run)\n",
    "{\"state\":\"failure\",\"context\":\"text-lint\",\"description\":\"PR body: .github/workflows/check-gated.yml runs from the default branch on its trigger pull_request_target: cite its job URL in bats-lang/re\",\"target_url\":\"https://github.com/o/r/actions/runs/1\"}\n")
  && _event_full("tests/events/gated-url.json", "tests/gated/changes-modified-gated.diff", 0, "",
    "{\"state\":\"success\",\"context\":\"text-lint\",\"description\":\"the PR body is in form\",\"target_url\":\"https://github.com/o/r/actions/runs/1\"}\n")
  && _event_full("tests/events/gated-no-url.json", "tests/gated/changes-modified-plain.diff", 0, "",
    "{\"state\":\"success\",\"context\":\"text-lint\",\"description\":\"the PR body is in form\",\"target_url\":\"https://github.com/o/r/actions/runs/1\"}\n")

(* a change that is not to a gated workflow needs no run: a plain workflow, a file that is not a
   workflow, a deleted workflow, no change at all *)
fn test_other_changes_need_no_scratch_run (): bool =
  _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-modified-plain.diff", 0, "")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-plain.diff", 0, "")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-other-file.diff", 0, "")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-deleted-gated.diff", 0, "")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-empty.diff", 0, "")

(* two changed files, one gated: one finding, for the gated one *)
fn test_one_finding_for_each_gated_file (): bool =
  _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-two-files.diff", 1,
    "PR body: .github/workflows/check-gated.yml runs from the default branch on its trigger pull_request_target: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")

(* #509, item 2 as written: every event of GitHub's table that runs the default branch's file is
   a trigger that gates, in the key form under on: (these fixtures change grown.yml, which the
   base has: a new file is not gated, #819) *)
fn test_every_default_branch_event_gates (): bool =
  _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-event-branch_protection_rule.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger branch_protection_rule: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-event-check_run.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger check_run: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-event-check_suite.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger check_suite: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-event-delete.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger delete: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-event-discussion.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger discussion: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-event-discussion_comment.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger discussion_comment: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-event-fork.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger fork: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-event-gollum.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger gollum: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-event-image_version.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger image_version: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-event-issue_comment.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger issue_comment: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-event-issues.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger issues: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-event-label.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger label: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-event-milestone.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger milestone: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-event-page_build.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger page_build: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-event-public.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger public: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-event-pull_request_target.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger pull_request_target: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-event-repository_dispatch.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger repository_dispatch: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-event-schedule.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger schedule: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-event-status.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger status: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-event-watch.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger watch: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-event-workflow_run.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger workflow_run: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")

(* the other forms of on:, a reusable workflow that names its callers' event, and the base copy *)
fn test_forms_of_on_gate (): bool =
  _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-form-single.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger issues: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-form-flow.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger label: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-form-flow-multiline.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger watch: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-form-list.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger fork: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-form-quoted-on.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger status: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-form-mapping-options.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger issues: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-form-called-on.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger pull_request_target: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-hunk-in-on-block.diff", 1,
    "PR body: .github/workflows/check-hunk.yml runs from the default branch on its trigger watch: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-base-gated-list.diff", 1,
    "PR body: .github/workflows/check-gated-list.yml runs from the default branch on its trigger issue_comment: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-base-gated-called.diff", 1,
    "PR body: .github/workflows/check-gated-called.yml runs from the default branch on its trigger pull_request_target: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")

(* the same words as a permission, in a comment, as an option of a trigger or in a step are not a trigger *)
fn test_permissions_and_words_do_not_gate (): bool =
  _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-plain-permission.diff", 0, "")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-plain-nested-word.diff", 0, "")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-plain-comment-word.diff", 0, "")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-plain-workflow-call-plain.diff", 0, "")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-plain-step-text.diff", 0, "")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-hunk-in-jobs.diff", 0, "")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-base-plain-permission.diff", 0, "")

(* The text as an array, its length the text's own (so it stays under 4096 in the type) *)
fn _short_text {text_len:nat | text_len < 4096} (text: string text_len)
  : @([m:agz] $A.arr(byte, m, $B.BUILDER_CAP), int text_len) = let
  var builder : $B.builder(0) = $B.create()
  val () = $B.bput(builder, text)
in $B.to_arr(builder) end

(* git, in the planted repository named (a directory of build/text-lint-changes-test, made again by
   each run of the case below), with a fixed identity and no signing: whether it succeeded *)
fn _planted_git {name_len:nat | name_len < 100}
  (name: string name_len, arguments: $L.listv($P.arg_entry)): bool = let
  var directory : $B.builder(0) = $B.create()
  val () = $B.bput(directory, "build/text-lint-changes-test/")
  val () = $B.bput(directory, name)
  val @(directory_array, directory_used) = $B.to_arr(directory)
in
  program_succeeds("git",
    $L.list_vt_cons(text_argument("-C"),
    $L.list_vt_cons(@(directory_array, directory_used),
    $L.list_vt_cons(text_argument("-c"),
    $L.list_vt_cons(text_argument("user.name=text-lint-test"),
    $L.list_vt_cons(text_argument("-c"),
    $L.list_vt_cons(text_argument("user.email=text-lint-test@example.com"),
    $L.list_vt_cons(text_argument("-c"),
    $L.list_vt_cons(text_argument("commit.gpgsign=false"), arguments)))))))))
end

(* Every file of the planted repository named added and committed *)
fn _planted_commit {name_len:nat | name_len < 100} (name: string name_len): bool =
  _planted_git(name, $L.list_vt_cons(text_argument("add"), $L.list_vt_cons(text_argument("-A"), $L.list_vt_nil())))
  && _planted_git(name, $L.list_vt_cons(text_argument("commit"), $L.list_vt_cons(text_argument("-q"),
       $L.list_vt_cons(text_argument("-m"), $L.list_vt_cons(text_argument("plant"), $L.list_vt_nil())))))

(* The planted repository's file, name/file, made or emptied to hold the text: whether it was written *)
fn _planted_file {name_len,file_len,text_len:nat | name_len < 100; file_len < 100}
  (name: string name_len, file: string file_len, text: string text_len): bool = let
  var path : $B.builder(0) = $B.create()
  val () = $B.bput(path, "build/text-lint-changes-test/")
  val () = $B.bput(path, name)
  val () = $B.bput(path, "/")
  val () = $B.bput(path, file)
  val @(path_array, path_used) = $B.to_arr(path)
  val @(path_frozen, path_view) = $A.freeze<byte>(path_array)
  val content = $B.sized_rope_create()
  val () = $B.sized_rope_bput(content, text)
  val written = write_rope_new_file(path_view, path_used, content)
  val () = $A.drop<byte>(path_frozen, path_view)
  val () = $A.free<byte>($A.thaw<byte>(path_frozen))
in written end

(* #935: the changes file holds the workflow changes of the pull request from the merge base, and
   not the base branch's own later change. Planted: a base repository with two workflows and a
   README; a clone of it, the pull request's head, that changes the workflow pull.yml and the
   README; then the base branch changes the workflow main.yml. The commits are read from git
   (git log --output); workflow_changes runs in base with the head checkout at ../head *)
fn test_changes_are_the_pull_request_s_from_the_merge_base (): bool = let
  val planted =
    program_succeeds("rm", $L.list_vt_cons(text_argument("-rf"), $L.list_vt_cons(text_argument("build/text-lint-changes-test"), $L.list_vt_nil())))
    && program_succeeds("mkdir", $L.list_vt_cons(text_argument("-p"),
         $L.list_vt_cons(text_argument("build/text-lint-changes-test/base/.github/workflows"), $L.list_vt_nil())))
    && program_succeeds("git", $L.list_vt_cons(text_argument("init"), $L.list_vt_cons(text_argument("-q"),
         $L.list_vt_cons(text_argument("build/text-lint-changes-test/base"), $L.list_vt_nil()))))
    && _planted_file("base", ".github/workflows/pull.yml", "name: pull\non: pull_request\n")
    && _planted_file("base", ".github/workflows/main.yml", "name: main\non: pull_request\n")
    && _planted_file("base", "README", "the planted repository\n")
    && _planted_commit("base")
    && program_succeeds("git", $L.list_vt_cons(text_argument("clone"), $L.list_vt_cons(text_argument("-q"),
         $L.list_vt_cons(text_argument("build/text-lint-changes-test/base"),
         $L.list_vt_cons(text_argument("build/text-lint-changes-test/head"), $L.list_vt_nil())))))
    && _planted_file("head", ".github/workflows/pull.yml", "name: pull\non: schedule\n")
    && _planted_file("head", "README", "the pull request's README\n")
    && _planted_commit("head")
    && _planted_file("base", ".github/workflows/main.yml", "name: main\non: schedule\n")
    && _planted_commit("base")
    && _planted_git("base", $L.list_vt_cons(text_argument("log"), $L.list_vt_cons(text_argument("-1"),
         $L.list_vt_cons(text_argument("--format=%H"), $L.list_vt_cons(text_argument("--output=../base-commit"), $L.list_vt_nil())))))
    && _planted_git("head", $L.list_vt_cons(text_argument("log"), $L.list_vt_cons(text_argument("-1"),
         $L.list_vt_cons(text_argument("--format=%H"), $L.list_vt_cons(text_argument("--output=../head-commit"), $L.list_vt_nil())))))
  val @(base_ok, base_array, base_len) = _file("build/text-lint-changes-test/base-commit")
  val @(head_ok, head_array, head_len) = _file("build/text-lint-changes-test/head-commit")
  val @(directory_array, directory_len) = _short_text("build/text-lint-changes-test/base")
  val @(head_directory_array, head_directory_len) = _short_text("../head")
  val @(changes_path_array, changes_path_len) = _short_text("../changes.diff")
  val @(base_frozen, base_view) = $A.freeze<byte>(base_array)
  val @(head_frozen, head_view) = $A.freeze<byte>(head_array)
  val @(directory_frozen, directory_view) = $A.freeze<byte>(directory_array)
  val @(head_directory_frozen, head_directory_view) = $A.freeze<byte>(head_directory_array)
  val @(changes_path_frozen, changes_path_view) = $A.freeze<byte>(changes_path_array)
  val base_stop = find_byte(base_view, base_len, 0, 10)
  val head_stop = find_byte(head_view, head_len, 0, 10)
  val written =
    (if base_stop > 4096 then false
     else if head_stop > 4096 then false
     else workflow_changes(directory_view, 0, directory_len, head_directory_view, 0, head_directory_len,
       base_view, 0, base_stop, head_view, 0, head_stop, changes_path_view, 0, changes_path_len)): bool
  val () = $A.drop<byte>(base_frozen, base_view)
  val () = $A.free<byte>($A.thaw<byte>(base_frozen))
  val () = $A.drop<byte>(head_frozen, head_view)
  val () = $A.free<byte>($A.thaw<byte>(head_frozen))
  val () = $A.drop<byte>(directory_frozen, directory_view)
  val () = $A.free<byte>($A.thaw<byte>(directory_frozen))
  val () = $A.drop<byte>(head_directory_frozen, head_directory_view)
  val () = $A.free<byte>($A.thaw<byte>(head_directory_frozen))
  val () = $A.drop<byte>(changes_path_frozen, changes_path_view)
  val () = $A.free<byte>($A.thaw<byte>(changes_path_frozen))
  val @(changes_ok, changes_array, changes_len) = _file("build/text-lint-changes-test/changes.diff")
  val @(changes_frozen, changes_view) = $A.freeze<byte>(changes_array)
  val pull_request_s = contains_text(changes_view, changes_len, 0,
      "diff --git a/.github/workflows/pull.yml b/.github/workflows/pull.yml\n")
    && contains_text(changes_view, changes_len, 0, "+on: schedule\n")
  val base_branch_s = contains_text(changes_view, changes_len, 0, "main.yml")
  val outside = contains_text(changes_view, changes_len, 0, "README")
  val () = $A.drop<byte>(changes_frozen, changes_view)
  val () = $A.free<byte>($A.thaw<byte>(changes_frozen))
  val () = if ~planted then println! ("the planted repositories could not be made") else ()
  val () = if ~written then println! ("workflow_changes failed") else ()
  val () = if ~pull_request_s then println! ("the changes file lacks the pull request's change of pull.yml") else ()
  val () = if base_branch_s then println! ("the changes file holds the base branch's own change of main.yml") else ()
  val () = if outside then println! ("the changes file holds a file outside .github/workflows/") else ()
in
  planted && base_ok && head_ok && written && changes_ok && pull_request_s && ~base_branch_s && ~outside
end

(* Whether the line put_run_end makes for the program and the end is the text *)
fn _run_line_is {program_len,expected_len:nat} (program: string program_len, ending: run_end, expected: string expected_len): bool = let
  val line = $B.sized_rope_create()
  val () = put_run_end(program, ending, line)
  val same = _rope_is(line, expected)
  val () = if ~same then println! ("the line for ", program, " is not: ", expected) else ()
in same end

(* sleep started, then killed with SIGKILL, then waited for: how it ended *)
fn _killed_sleep {sleep_len:nat | sleep_len < 100} (sleep: string sleep_len): run_end = let
  val @(nul | path) = $P.path_of_string_proved(sleep)
  val @(frozen, view) = $A.barr_freeze(path)
  val spawned = $P.spawn_inherit_env_unreaped(nul | view,
    $L.list_vt_cons(text_argument(sleep), $L.list_vt_cons(text_argument("60"), $L.list_vt_nil())),
    $P.inherit(), $P.inherit(), $P.inherit())
  val () = $A.cborrow_drop(frozen, view)
  val () = $A.barr_free($A.barr_thaw(frozen))
in
  case+ spawned of
  | ~$R.err(errno) => Run_not_started(errno)
  | ~$R.ok(started) => let
      val+ ~$P.spawned_mk(child, input, output, errors) = started
      val () = $P.pipe_end_close(input)
      val () = $P.pipe_end_close(output)
      val () = $P.pipe_end_close(errors)
      val sent = $P.child_signal(child, $P.signal_kill())
      val () =
        (case+ sent of
         | ~$P.signal_sent() => ()
         | ~$P.signal_no_process() => println! ("sleep was gone before the signal")
         | ~$P.signal_not_permitted() => println! ("the signal to sleep was not permitted")
         | ~$P.signal_unexpected(code) => println! ("the signal to sleep answered ", code))
    in run_end_of($P.unreaped_wait(child)) end
end

(* #935: every end of a run of a program is said in one line, with its number and the step to take.
   A program found nowhere on PATH is not started (ENOENT, 2); sleep killed by SIGKILL (9) is ended
   by that signal; and the line of every outcome constructor of the process package is the text
   below, the constructors made here *)
fn test_changes_says_every_end_of_a_run (): bool =
  _run_line_is("text-lint-test-no-such-program", run_program("text-lint-test-no-such-program", $L.list_vt_nil()),
    "text-lint: text-lint-test-no-such-program could not be started, errno 2: check that text-lint-test-no-such-program is installed and on PATH\n")
  && _run_line_is("sleep", _killed_sleep("sleep"),
    "text-lint: sleep was ended by signal 9: run the command again, and look for what killed it (the runner's memory or time limit)\n")
  && _run_line_is("git", run_end_of($P.child_exited(0)), "")
  && _run_line_is("git", run_end_of($P.child_exited(128)),
    "text-lint: git exited with status 128: read git's error above and fix what it names\n")
  && _run_line_is("git", run_end_of($P.child_signaled(15)),
    "text-lint: git was ended by signal 15: run the command again, and look for what killed it (the runner's memory or time limit)\n")
  && _run_line_is("git", run_end_of($P.child_wait_failed(4)),
    "text-lint: waiting for git failed, errno 4: its outcome is not known; run the command again\n")
  && _run_line_is("git", run_end_of($P.child_wait_unexpected(4991)),
    "text-lint: waitpid answered 4991 for git, which is neither an exit nor a signal: file a bug of the process package with the status\n")
  && _run_line_is("git", Run_not_started(13),
    "text-lint: git could not be started, errno 13: check that git is installed and on PATH\n")

(* #935: the binary says on standard error that git could not be started and that the changes file
   was not written, and exits 1. dist/debug/text_lint (made by bats build) runs through env with a
   PATH that holds no git, its standard error sent to build/text-lint-no-git.err; git never starts,
   so its five arguments are any text under build/ and no repository is needed *)
fn test_changes_says_on_standard_error_that_git_could_not_be_started (): bool = let
  var path : $B.builder(0) = $B.create()
  val () = $B.bput(path, "build/text-lint-no-git.err")
  val () = $B.put_char(path, 0)
  val @(path_array, _) = $B.to_arr(path)
  val @(path_frozen, path_view) = $A.freeze<byte>(path_array)
  val opened = $F.file_open(path_view, 524288, $F.WriteOnly(), $F.CreateOrTruncate(), 420)
  val () = $A.drop<byte>(path_frozen, path_view)
  val () = $A.free<byte>($A.thaw<byte>(path_frozen))
  val ending =
    (case+ opened of
     | ~$R.err(_) => Run_not_started(0)
     | ~$R.ok(fd) => run_program_with("env",
         $L.list_vt_cons(text_argument("PATH=/text-lint-test-no-such-directory"),
         $L.list_vt_cons(text_argument("dist/debug/text_lint"),
         $L.list_vt_cons(text_argument("changes"),
         $L.list_vt_cons(text_argument("build/text-lint-no-git-base"),
         $L.list_vt_cons(text_argument("build/text-lint-no-git-head"),
         $L.list_vt_cons(text_argument("build/text-lint-no-git-base-commit"),
         $L.list_vt_cons(text_argument("build/text-lint-no-git-head-commit"),
         $L.list_vt_cons(text_argument("build/text-lint-no-git.diff"), $L.list_vt_nil())))))))),
         $P.inherit_fd(fd))): run_end
  val exited_one = (case+ ending of | Run_exited(code) => code = 1 | _ => false): bool
  val () =
    (if exited_one then ()
     else let
       val got = $B.sized_rope_create()
       val () = put_run_end("dist/debug/text_lint", ending, got)
       val () = println! ("dist/debug/text_lint did not exit with status 1; its end:")
     in print_rope(got) end)
  val @(read_ok, error_array, error_len) = _file("build/text-lint-no-git.err")
  val @(error_frozen, error_view) = $A.freeze<byte>(error_array)
  val expected = "text-lint: git could not be started, errno 2: check that git is installed and on PATH\ntext-lint: the changes file was not written (the line above says why)\n"
  val expected_len = text_length(expected)
  val same =
    (if error_len = expected_len then _equal_from(error_view, error_len, 0, expected, 0) else false): bool
  val () =
    (if same then ()
     else let
       val () = println! ("the standard error of dist/debug/text_lint was not the two lines; it was:")
     in print_range(error_view, 0, error_len) end)
  val () = $A.drop<byte>(error_frozen, error_view)
  val () = $A.free<byte>($A.thaw<byte>(error_frozen))
in
  exited_one && read_ok && same
end

(* #597: quire's real on: block (push, pull_request, merge_group, workflow_dispatch, schedule) with
   a changed step needs no scratch-run: the pull request's own run executes the step; the same
   when the pull_request trigger is added by the change itself *)
fn test_pull_request_or_push_beside_a_gated_event_is_not_gated (): bool =
  _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-quire-step.diff", 0, "")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-schedule-and-pull-request.diff", 0, "")

(* #597, the nearest inputs that stay refused: a file with only schedule, a file with only
   pull_request_target (whose name starts with pull_request), and a file with only schedule whose
   permissions, condition and step text hold the words pull_request and push; the finding names the
   file and the trigger *)
fn test_only_gated_triggers_are_still_refused (): bool =
  _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-schedule-only-step.diff", 1,
    "PR body: .github/workflows/check-schedule-only.yml runs from the default branch on its trigger schedule: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-target-only-step.diff", 1,
    "PR body: .github/workflows/check-target-only.yml runs from the default branch on its trigger pull_request_target: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-schedule-words-step.diff", 1,
    "PR body: .github/workflows/check-schedule-words.yml runs from the default branch on its trigger schedule: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-schedule-and-target.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger schedule: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")

(* #940, the path rule: a file under a tests/ directory is a fixture, never judged; the same lines
   with the path taken from tests/review, where no tests/ comes before the src/, are *)
fn test_review_judges_no_file_under_tests (): bool =
  _review_is(Check_reporting(), "tests/review/fixture-path.diff", ".", ".", "", 0, true, "")
  && _review_is(Check_reporting(), "tests/review/default-arm.diff", "tests/review", "../..", "", 1, true,
    "sample/src/lib.bats:31: a match of constructors has a default arm (_ or a name alone), so a constructor added later is handled without being named: match each constructor by name\n")

(* #940, reporting: an added arm _ of a match of constructors is a finding, with its line and step;
   the arms of a match that names every constructor are not *)
fn test_review_finds_a_default_arm (): bool =
  _review_is(Check_reporting(), "tests/review/default-arm.diff", "tests/review", "../..", "", 1, true,
    "sample/src/lib.bats:31: a match of constructors has a default arm (_ or a name alone), so a constructor added later is handled without being named: match each constructor by name\n")
  && _review_is(Check_reporting(), "tests/review/default-arm-control.diff", "tests/review", "../..", "", 0, true, "")

(* #940, reporting: an added case (not case+) over constructors is a finding *)
fn test_review_finds_a_plain_case (): bool =
  _review_is(Check_reporting(), "tests/review/plain-case.diff", "tests/review", "../..", "", 1, true,
    "sample/src/lib.bats:36: a match of constructors opens with case or case-, which leaves a constructor out with only a warning: write case+\n")

(* #940, reporting: prerr_color, print_color with prerr_string for print_string (#934's
   _prerr_range), is a finding that names the first; a change of color_name, which has no copy,
   is not. A package at the top of the repository (its path src/lib.bats) with both added: each
   names the other and neither names itself *)
fn test_review_finds_a_copied_printer (): bool =
  _review_is(Check_reporting(), "tests/review/copied-printer.diff", "tests/review", "../..", "", 1, true,
    "sample/src/lib.bats:52: a copy of the definition at sample/src/lib.bats:43: the same tokens, names and constants aside: make one function of the two, with what differs as a parameter\n")
  && _review_is(Check_reporting(), "tests/review/copied-printer-control.diff", "tests/review", "../..", "", 0, true, "")
  && _review_is(Check_reporting(), "tests/review/copied-pair.diff", "tests/review/sample", "../../..", "", 2, true,
    "src/lib.bats:43: a copy of the definition at src/lib.bats:52: the same tokens, names and constants aside: make one function of the two, with what differs as a parameter\nsrc/lib.bats:52: a copy of the definition at src/lib.bats:43: the same tokens, names and constants aside: make one function of the two, with what differs as a parameter\n")

(* #940: a changed file that is not there is a finding, for each check *)
fn test_review_says_a_file_is_not_read (): bool =
  _review_is(Check_reporting(), "tests/review/missing.diff", "tests/review", "../..", "", 1, true,
    "missing/src/lib.bats: the file cannot be read: check that it is there and readable from the directory text-lint runs in, where the paths of the changes start\n")
  && _review_is(Check_mutants(), "tests/review/missing.diff", "tests/review", "../..", "", 1, true,
    "missing/src/lib.bats: the file cannot be read: check that it is there and readable from the directory text-lint runs in, where the paths of the changes start\n")

(* #940, reporting: in listing/src, a directory named directory.bats cannot be read as a file, and
   src/bin is a file, which cannot be listed (a src that is a file could not hold the changed
   file, so the file is its bin) *)
fn test_review_says_what_of_the_package_it_cannot_read (): bool =
  _review_is(Check_reporting(), "tests/review/listing.diff", "tests/review", "../..", "", 2, true,
    "listing/src/directory.bats: the file cannot be read: check that it is there and readable from the directory text-lint runs in, where the paths of the changes start\nlisting/src/bin: the directory cannot be listed: check that it is a directory and readable\n")

(* #940: a changed file one byte longer than text-lint reads is a finding *)
fn test_review_says_a_file_is_too_long (): bool =
  _huge_made()
  && _review_is(Check_reporting(), "tests/review/huge.diff", ".", ".", "", 1, true,
    "build/review-huge/src/huge.bats: the file is longer than text-lint reads (524288 bytes): split it into modules\n")

(* #940: a changed path of 4106 bytes is a finding, which shows its first 64 *)
fn test_review_says_a_path_is_too_long (): bool =
  _review_is(Check_reporting(), "tests/review/long-path.diff", ".", ".", "", 1, true,
    "a/a/a/a/a/a/a/a/a/a/a/a/a/a/a/a/a/a/a/a/a/a/a/a/a/a/a/a/a/a/a/a/: the path (its first 64 bytes here) is longer than text-lint reads (4096 bytes): shorten it\n")

(* The mutants check of the changes (tests/review/arms.diff) in build/review-sample (bats runs
   there, so the repository is four directories up) *)
fn _sample_judged {changes_len:nat | changes_len < 200} (changes: string changes_len): bool =
  _review_is(Check_mutants(), changes, ".", ".", "../../../..", 2, true,
    "build/review-sample/src/lib.bats:24: the tests pass with this arm's handling replaced by a stop (exit 97): add a test that fails without this arm's handling\nbuild/review-sample/src/lib.bats:14: caught, with the arm's handling its words changed (a letter of each string in the other case)\nbuild/review-sample/src/lib.bats:16: the tests pass with this arm's handling its words changed (a letter of each string in the other case): add a test that fails without this arm's handling\n")

(* #940, mutants: in a fresh copy of tests/review/sample, whose tests need color_name's red and
   green arms and not its blue one nor is_red's blue one, the red arm's words changed fail a test
   (caught) and the two blue arms are findings: color_name's with its words changed, is_red's (no
   string) with a stop *)
fn test_review_mutates_each_changed_arm (): bool =
  _sample_fresh() && _sample_judged("tests/review/arms.diff")

(* #940, mutants: a copy left changed by a run that ended inside a change is made again before
   the check, so the check says what it says of a fresh copy. tools-test's mutants of text-lint
   itself (run 48055552219) ended such a run with a stop while tests/review/sample was changed,
   and every later run tested the changed fixture. Here the copy left is one that does not build *)
fn test_review_mutates_a_fresh_copy_of_a_changed_one (): bool =
  _sample_fresh() && _removed("build/review-sample/src/lib.bats")
  && _written("build/review-sample/src/lib.bats", _rope_of("x\n"))
  && test_review_mutates_each_changed_arm()

(* #940, mutants: a package that does not build with no change, and one whose tests fail with no
   change, are findings about the package; no arm of theirs is changed *)
fn test_review_needs_the_package_to_pass_first (): bool =
  _review_is(Check_mutants(), "tests/review/broken.diff", "tests/review", "../..", "../../../../..", 1, true,
    "broken: the package does not build with no change: run bats check and bats build in it and fix what they say\n")
  && _review_is(Check_mutants(), "tests/review/failing.diff", "tests/review", "../..", "../../../../..", 1, true,
    "failing: the package's tests fail with no change: run its tests (bats test, tests/static/run.sh, tests/dynamic/run.sh) and fix them first\n")

(* #940, mutants: in a fresh copy of tests/review/release, its arm with its words changed
   type-checks (bats check passes) and does not build (bats build fails): never built, not caught *)
fn test_review_says_a_change_that_does_not_build (): bool =
  _fresh("build/review-release", "build/review-release/src/bin",
    "tests/review/release/bats.toml", "build/review-release/bats.toml",
    "tests/review/release/bats.lock", "build/review-release/bats.lock",
    "tests/review/release/src/bin/release.bats", "build/review-release/src/bin/release.bats")
  && _review_is(Check_mutants(), "tests/review/release.diff", ".", ".", "../../../..", 1, true,
    "build/review-release/src/bin/release.bats:20: the package does not build with this arm's handling its words changed (a letter of each string in the other case): move the arm's handling to a function it calls, which a stop can replace\n")

(* #940, mutants: a tests/static/run.sh that is not executable cannot be started (EACCES): the
   run is not judged, its line is on standard error, and the check stops *)
fn test_review_stops_at_a_run_it_cannot_judge (): bool =
  _review_is(Check_mutants(), "tests/review/unrunnable.diff", "tests/review", "../..", "../../../../..", 0, false, "")

(* #940, mutants: build/review-removed's run with no change removes src/lib.bats (its
   tests/dynamic/run.sh is rm, given src/lib.bats as the repository, which a package with no
   dependency does not read): the change cannot be written over it, nor the file put back *)
fn test_review_says_a_file_it_cannot_write (): bool =
  _removed_made()
  && _review_is(Check_mutants(), "tests/review/removed.diff", ".", ".", "src/lib.bats", 2, false,
    "build/review-removed/src/lib.bats: a change could not be written over the file: make the file writable and run the check again\nbuild/review-removed/src/lib.bats: the file could not be put back after a change, so it holds the change now: put it back with git checkout before anything else\n")

(* #940: the line of every finding, made from its data by put_finding *)
fn test_review_says_every_finding (): bool =
  _finding_is(Default_arm(4),
    "tests/x.bats:4: a match of constructors has a default arm (_ or a name alone), so a constructor added later is handled without being named: match each constructor by name\n")
  && _finding_is(Plain_case(9),
    "tests/x.bats:9: a match of constructors opens with case or case-, which leaves a constructor out with only a warning: write case+\n")
  && _finding_is(_copied_finding(),
    "tests/x.bats:3: a copy of the definition at tests/y.bats:7: the same tokens, names and constants aside: make one function of the two, with what differs as a parameter\n")
  && _finding_is(Mutant_survived(5, Words_mutant()),
    "tests/x.bats:5: the tests pass with this arm's handling its words changed (a letter of each string in the other case): add a test that fails without this arm's handling\n")
  && _finding_is(Mutant_survived(6, Stop_mutant()),
    "tests/x.bats:6: the tests pass with this arm's handling replaced by a stop (exit 97): add a test that fails without this arm's handling\n")
  && _finding_is(Mutant_never_built(8, Stop_mutant()),
    "tests/x.bats:8: the package does not build with this arm's handling replaced by a stop (exit 97): move the arm's handling to a function it calls, which a stop can replace\n")
  && _finding_is(Package_not_built(),
    "tests/x.bats: the package does not build with no change: run bats check and bats build in it and fix what they say\n")
  && _finding_is(Package_tests_fail(),
    "tests/x.bats: the package's tests fail with no change: run its tests (bats test, tests/static/run.sh, tests/dynamic/run.sh) and fix them first\n")
  && _finding_is(File_too_long(),
    "tests/x.bats: the file is longer than text-lint reads (524288 bytes): split it into modules\n")
  && _finding_is(File_not_read(),
    "tests/x.bats: the file cannot be read: check that it is there and readable from the directory text-lint runs in, where the paths of the changes start\n")
  && _finding_is(Directory_not_listed(),
    "tests/x.bats: the directory cannot be listed: check that it is a directory and readable\n")
  && _finding_is(Mutant_not_written(),
    "tests/x.bats: a change could not be written over the file: make the file writable and run the check again\n")
  && _finding_is(File_not_restored(),
    "tests/x.bats: the file could not be put back after a change, so it holds the change now: put it back with git checkout before anything else\n")
  && _finding_is(Path_too_long(),
    "tests/x.bats: the path (its first 64 bytes here) is longer than text-lint reads (4096 bytes): shorten it\n")

(* #940: the verdict of each end of a run, the ends no run of a test gives built here: a success
   passed; an exit or a signal failed, with no line (the run's output is not shown, so a line
   pointing at it would name nothing); the rest are not judged, each with put_run_end's line *)
fn test_review_judges_every_end_of_a_run (): bool =
  _verdict_is(Run_succeeded(), 0, "")
  && _verdict_is(Run_exited(1), 1, "")
  && _verdict_is(Run_signaled(9), 1, "")
  && _verdict_is(Run_not_started(2), 2,
    "text-lint: bats could not be started, errno 2: check that bats is installed and on PATH\n")
  && _verdict_is(Run_wait_failed(4), 2,
    "text-lint: waiting for bats failed, errno 4: its outcome is not known; run the command again\n")
  && _verdict_is(Run_wait_unexpected(4991), 2,
    "text-lint: waitpid answered 4991 for bats, which is neither an exit nor a signal: file a bug of the process package with the status\n")
  && _verdict_is(Run_directory_failed(2), 2,
    "text-lint: bats could not enter its directory, errno 2: check that the directory is there, relative to the one text-lint runs in\n")

(* #940: program_succeeds for real runs (true, false, a program found nowhere), and end_succeeded,
   which it calls, for every end *)
fn test_program_succeeds_only_for_a_success (): bool =
  program_succeeds("true", $L.list_vt_nil())
  && ~program_succeeds("false", $L.list_vt_nil())
  && ~program_succeeds("text-lint-test-no-such-program", $L.list_vt_nil())
  && end_succeeded("git", Run_succeeded())
  && ~end_succeeded("git", Run_not_started(2))
  && ~end_succeeded("git", Run_exited(1))
  && ~end_succeeded("git", Run_signaled(9))
  && ~end_succeeded("git", Run_wait_failed(4))
  && ~end_succeeded("git", Run_wait_unexpected(4991))
  && ~end_succeeded("git", Run_directory_failed(2))

(* #940: a run in a directory that is not there is said with its errno (ENOENT, 2), and so is a
   program found nowhere in one that is *)
fn test_a_run_in_a_directory_says_how_it_failed (): bool = let
  var missing : $B.builder(0) = $B.create()
  val () = $B.bput(missing, "tests/review/no-such-directory")
  val @(missing_array, missing_len) = $B.to_arr(missing)
  val @(missing_frozen, missing_view) = $A.freeze<byte>(missing_array)
  val not_entered = run_in_directory(missing_view, 0, missing_len, "true", $L.list_vt_nil())
  val () = $A.drop<byte>(missing_frozen, missing_view)
  val () = $A.free<byte>($A.thaw<byte>(missing_frozen))
  var there : $B.builder(0) = $B.create()
  val () = $B.bput(there, "tests/review")
  val @(there_array, there_len) = $B.to_arr(there)
  val @(there_frozen, there_view) = $A.freeze<byte>(there_array)
  val not_started = run_in_directory(there_view, 0, there_len, "text-lint-test-no-such-program", $L.list_vt_nil())
  val () = $A.drop<byte>(there_frozen, there_view)
  val () = $A.free<byte>($A.thaw<byte>(there_frozen))
in
  _run_line_is("true", not_entered,
    "text-lint: true could not enter its directory, errno 2: check that the directory is there, relative to the one text-lint runs in\n")
  && _run_line_is("text-lint-test-no-such-program", not_started,
    "text-lint: text-lint-test-no-such-program could not be started, errno 2: check that text-lint-test-no-such-program is installed and on PATH\n")
end

end
