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
staload "source.sats"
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
fn _review_within {changes_len,place_len,back_len,repository_len,expected_len:nat | changes_len < 200;
  place_len < 200; back_len < 200; repository_len < 4096}{seconds:pos}
  (seconds: int seconds, check: review_check, changes_path: string changes_len, place: string place_len,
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
  val @(found, ran) = review(check, changes_view, changes_used, seconds, repository_view, 0, repository_used, out)
  val left = _entered(back)
  val () = $A.drop<byte>(changes_frozen, changes_view)
  val () = $A.free<byte>($A.thaw<byte>(changes_frozen))
  val () = $A.drop<byte>(repository_frozen, repository_view)
  val () = $A.free<byte>($A.thaw<byte>(repository_frozen))
  val same = _rope_is(out, expected)
  val () = if ~same then println! ("the review of ", changes_path, " is not: ", expected) else ()
  val () = if found <> count then println! ("the review of ", changes_path, " found ", found) else ()
in changes_ok && entered && left && found = count && ran = whole && same end

(* _review_within with the seconds of text_lint's own runs (STEP_SECONDS) *)
fn _review_is {changes_len,place_len,back_len,repository_len,expected_len:nat | changes_len < 200;
  place_len < 200; back_len < 200; repository_len < 4096}
  (check: review_check, changes_path: string changes_len, place: string place_len,
   back: string back_len, repository: string repository_len, count: int, whole: bool,
   expected: string expected_len): bool =
  _review_within(STEP_SECONDS, check, changes_path, place, back, repository, count, whole, expected)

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

(* The directory removed, the directory at made (the directory itself or one in it) created, and
   the text written to the path: whether all of it was done *)
fn _file_made {directory_len,made_len,path_len:nat | directory_len < 200; made_len < 200; path_len < 200}
  (directory: string directory_len, made: string made_len, path: string path_len, text: $B.sized_rope): bool =
  if _removed(directory) && _made(made) then _written(path, text)
  else let val () = discard_rope(text) in false end

(* The directory removed and made again with sources (its src) in it, and the source and the
   changes written to the two paths in it: whether all of it was done *)
fn _sources_made {directory_len,sources_len,source_path_len,changes_path_len:nat | directory_len < 200;
  sources_len < 200; source_path_len < 200; changes_path_len < 200}
  (directory: string directory_len, sources: string sources_len, source_path: string source_path_len,
   source: $B.sized_rope, changes_path: string changes_path_len, changes: $B.sized_rope): bool = let
  val ready = _removed(directory) && _made(sources)
in
  if ready then let
    val source_written = _written(source_path, source)
    val changes_written = _written(changes_path, changes)
  in source_written && changes_written end
  else let
    val () = discard_rope(source)
    val () = discard_rope(changes)
  in false end
end

(* build/review-huge/src/huge.bats: a comment of 524289 bytes, one more than text-lint reads *)
fn _huge_made (): bool = let
  val rope = _rope_of("(*")
  val () = _put_bytes(rope, 524285)
  val () = $B.sized_rope_bput(rope, "*)")
in _file_made("build/review-huge", "build/review-huge/src", "build/review-huge/src/huge.bats", rope) end

(* The lines from line to last of build/review-deep/src/lib.bats, each a one-line definition, each
   with a + before it when added (its line of the diff) *)
fun _put_definitions {last:nat}{line:nat | line <= last + 1} .<last + 1 - line>.
  (rope: !$B.sized_rope, line: int line, last: int last, added: bool): void =
  if line > last then ()
  else let
    val () = if added then $B.sized_rope_bput(rope, "+") else ()
    val () = $B.sized_rope_bput(rope, "fn emit_line_")
    val () = put_number(rope, line)
    val () = $B.sized_rope_bput(rope, " (b: !$B.builder(0)): void = $B.bput(b,\"line ")
    val () = put_number(rope, line)
    val () = $B.sized_rope_bput(rope, "\\n\")\n")
  in _put_definitions(rope, line + 1, last, added) end

(* The text appended to the rope count times *)
fun _put_times {text_len:nat}{count:nat} .<count>.
  (rope: !$B.sized_rope, text: string text_len, count: int count): void =
  if count <= 0 then ()
  else let val () = $B.sized_rope_bput(rope, text) in _put_times(rope, text, count - 1) end

(* The last two lines of build/review-deep/src/lib.bats, each with a + before it when added: a
   datatype, and a match of its constructors with a default arm after 80000 groups () at its level *)
fn _put_default_arm (rope: !$B.sized_rope, added: bool): void = let
  val () = if added then $B.sized_rope_bput(rope, "+") else ()
  val () = $B.sized_rope_bput(rope, "datatype emit_kind = Emit_one | Emit_two\n")
  val () = if added then $B.sized_rope_bput(rope, "+") else ()
  val () = $B.sized_rope_bput(rope, "fn emit_kind_number (k: emit_kind): int = begin ")
  val () = _put_times(rope, "()", 80000)
in $B.sized_rope_bput(rope, " case+ k of | Emit_one() => 1 | _ => 0 end\n") end

(* build/review-deep: src/lib.bats of 4000 one-line definitions (some 80000 tokens, the shape of
   bridge's js_emitter.bats) and a default arm after 80000 groups, and changes.diff, which adds
   every line of it (#1213, keyword: text-lint tail calls) *)
fn _deep_made (): bool = let
  val source = $B.sized_rope_create()
  val () = _put_definitions(source, 1, 4000, false)
  val () = _put_default_arm(source, false)
  val changes = _rope_of("diff --git a/src/lib.bats b/src/lib.bats\nnew file mode 100644\n--- /dev/null\n+++ b/src/lib.bats\n@@ -0,0 +1,4002 @@\n")
  val () = _put_definitions(changes, 1, 4000, true)
  val () = _put_default_arm(changes, true)
in
  _sources_made("build/review-deep", "build/review-deep/src", "build/review-deep/src/lib.bats", source,
    "build/review-deep/changes.diff", changes)
end

(* The diff (git diff -U0) of src/lib.bats whose hunk is the lines *)
fn _changes_of {lines_len:nat} (lines: string lines_len): $B.sized_rope = let
  val changes = _rope_of("diff --git a/src/lib.bats b/src/lib.bats\n--- a/src/lib.bats\n+++ b/src/lib.bats\n")
  val () = $B.sized_rope_bput(changes, lines)
in changes end

(* build/review-groups: src/lib.bats of 524288 bytes, the most text-lint reads, whose first line is
   262115 groups () and whose match after them, in a group, has a default arm on line 4;
   src/stray.bats, whose match has a closer of no group before its default arm on line 4 (the
   scan for the arm's match ends there); and changes.diff, which adds both lines (#1219, keyword:
   text-lint tail calls) *)
fn _groups_made (): bool = let
  val source = _rope_of("val groups = ")
  val () = _put_times(source, "()", 262115)
  val () = $B.sized_rope_bput(source, "\nval x = (case y of\n  | A() => 1\n  | _ => 0)\n")
  val changes = _changes_of("@@ -3,0 +4 @@\n+  | _ => 0)\n")
  val () = $B.sized_rope_bput(changes,
    "diff --git a/src/stray.bats b/src/stray.bats\n--- a/src/stray.bats\n+++ b/src/stray.bats\n@@ -3,0 +4 @@\n+  | _ => 0\n")
in
  _sources_made("build/review-groups", "build/review-groups/src", "build/review-groups/src/lib.bats", source,
    "build/review-groups/changes.diff", changes)
  && _written("build/review-groups/src/stray.bats", _rope_of("val x = case y of\n  | A() => 1\n  )\n  | _ => 0\n"))
end

(* build/review-nested: src/lib.bats of 524288 bytes, the most text-lint reads, a case nested in
   the body of the arm of the one before it 30839 times (each arm a default one, so no arm is
   judged), and changes.diff, which adds its line (#1219, keyword: text-lint tail calls) *)
fn _nested_made (): bool = let
  val source = _rope_of("val x = ")
  val () = _put_times(source, "case a of | _ => ", 30839)
  val () = _put_times(source, " ", 15)
  val () = $B.sized_rope_bput(source, "0\n")
in
  _sources_made("build/review-nested", "build/review-nested/src", "build/review-nested/src/lib.bats", source,
    "build/review-nested/changes.diff", _changes_of("@@ -0,0 +1 @@\n+val x = 0\n"))
end

(* build/lint-newlines/body: a pull request body of 524288 newlines, the most text-lint reads
   (#1219, keyword: text-lint tail calls) *)
fn _newlines_made (): bool = let
  val body = $B.sized_rope_create()
  val () = _put_times(body, "\n", 524288)
in _file_made("build/lint-newlines", "build/lint-newlines", "build/lint-newlines/body", body) end

(* sh run with the arguments (its own name first) in the directory (from tools/text-lint), its
   standard streams /dev/null: its exit status, else -1 with a line that says how it ended *)
fn _sh_status_in {directory_len:nat | directory_len < 524288}
  (directory: string directory_len, arguments: $L.listv($P.arg_entry)): int = let
  val (path_nul | path) = $P.path_of_string_proved("sh")
  val @(path_frozen, path_view) = $A.barr_freeze(path)
  val (directory_nul | directory_path) = $P.path_of_string_proved(directory)
  val @(directory_frozen, directory_view) = $A.barr_freeze(directory_path)
  val started = $P.spawn_in_directory_proved(path_nul, directory_nul | path_view, directory_view, arguments,
    $L.list_vt_nil(), $P.dev_null(), $P.dev_null(), $P.dev_null())
  val () = $A.cborrow_drop(path_frozen, path_view)
  val () = $A.barr_free($A.barr_thaw(path_frozen))
  val () = $A.cborrow_drop(directory_frozen, directory_view)
  val () = $A.barr_free($A.barr_thaw(directory_frozen))
in
  case+ started of
  | ~$P.spawn_failed(errno) => let val () = println! ("sh could not be started, errno ", errno) in ~1 end
  | ~$P.spawn_directory_failed(errno) => let
      val () = println! (directory, " could not be entered, errno ", errno)
    in ~1 end
  | ~$P.spawn_started(~$P.spawn_pipes_mk(child, input, output, errors)) => let
      val () = $P.pipe_end_close(input)
      val () = $P.pipe_end_close(output)
      val () = $P.pipe_end_close(errors)
    in
      case+ $P.child_wait_outcome(child) of
      | ~$P.child_exited(status) => status
      | ~$P.child_signaled(signal) => let val () = println! ("the run of sh was killed by signal ", signal) in ~1 end
      | ~$P.child_wait_failed(errno) => let val () = println! ("waiting for sh failed, errno ", errno) in ~1 end
      | ~$P.child_wait_unexpected(raw) => let
          val () = println! ("waiting for sh answered ", raw, ", neither an exit nor a signal")
        in ~1 end
    end
end

(* The debug binary run with the arguments in the directory (two levels below tools/text-lint) under
   a stack of 8 MB, what the default is and what CI runs it with, its standard output to output_path
   and its standard error to error_path (from tools/text-lint): whether it exited with the status,
   wrote the output and nothing on standard error (an overflow ends it with a signal). The limit is
   sh's ulimit -s, the one shell line, until process has a stack limit (bats-lang/process#152;
   keyword: text-lint tail calls) *)
fn _lint_in_stack_of_8_mb {directory_len,output_path_len,error_path_len,expected_len:nat |
  directory_len < 200; output_path_len < 200; error_path_len < 200}
  (directory: string directory_len, output_path: string output_path_len, error_path: string error_path_len,
   arguments: $L.listv($P.arg_entry), expected_status: int, expected: string expected_len): bool = let
  val status = _sh_status_in(directory, $L.list_vt_cons(text_argument("sh"),
    $L.list_vt_cons(text_argument("-c"),
    $L.list_vt_cons(text_argument("ulimit -s 8192 && exec \"$0\" \"$@\" > lint.out 2> lint.err"),
    $L.list_vt_cons(text_argument("../../dist/debug/text_lint"), arguments)))))
  val () = if status = expected_status || status < 0 then ()
    else println! ("text_lint in a stack of 8 MB in ", directory, " exited with status ", status)
  val @(output_read, output_array, output_len) = _file(output_path)
  val @(output_frozen, output_view) = $A.freeze<byte>(output_array)
  val same = (if output_len = text_length(expected) then _equal_from(output_view, output_len, 0, expected, 0)
    else false): bool
  val () = if same then () else println! ("text_lint in a stack of 8 MB in ", directory, " did not write: ", expected)
  val () = $A.drop<byte>(output_frozen, output_view)
  val () = $A.free<byte>($A.thaw<byte>(output_frozen))
  val @(error_read, error_array, error_len) = _file(error_path)
  val () = $A.free<byte>(error_array)
  val () = if error_len = 0 then () else println! ("text_lint in a stack of 8 MB in ", directory, " wrote on standard error")
in
  status = expected_status && output_read && same && error_read && error_len = 0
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

(* Whether a link at the path link to the path target was made *)
fn _linked {target_len,link_len:nat | target_len < 200; link_len < 200}
  (target: string target_len, link: string link_len): bool = let
  val @(target_array, _) = _path_of(target)
  val @(target_frozen, target_view) = $A.freeze<byte>(target_array)
  val @(link_array, _) = _path_of(link)
  val @(link_frozen, link_view) = $A.freeze<byte>(link_array)
  val linked =
    (case+ $F.file_symlink(target_view, 524288, link_view, 524288) of
     | ~$F.SymlinkMade() => true
     | ~$F.SymlinkFailed(_) => false): bool
  val () = $A.drop<byte>(target_frozen, target_view)
  val () = $A.free<byte>($A.thaw<byte>(target_frozen))
  val () = $A.drop<byte>(link_frozen, link_view)
  val () = $A.free<byte>($A.thaw<byte>(link_frozen))
in linked end

(* build/review-removed: a package whose tests/dynamic/run.sh is rm, which the steps run with the
   repository given, src/lib.bats: the run with no change removes the file the change is then
   written over *)
fn _removed_made (): bool =
  _removed("build/review-removed") && _made("build/review-removed/src")
  && _made("build/review-removed/tests/dynamic")
  && _written("build/review-removed/bats.toml",
    _rope_of("[package]\nname = \"review-removed\"\nkind = \"lib\"\nunsafe = false\n\n[dependencies]\n"))
  && _written("build/review-removed/bats.lock", $B.sized_rope_create())
  && _written("build/review-removed/src/lib.bats",
    _rope_of("#include \"share/atspre_staload.hats\"\n\n#pub datatype shade = Light | Dark\n\n#pub fn shade_of (s: shade): int\n\nimplement shade_of (s) =\n  case+ s of\n  | Light() => 1\n  | Dark() => 2\n"))
  && _linked("/bin/rm", "build/review-removed/tests/dynamic/run.sh")

(* build/review-fixtures, a fresh copy of tests/review/fixtures: its package and the four files of
   its reject fixture (tests/static holds bats fixtures and no run.sh, #1042) *)
fn _fixtures_fresh (): bool =
  _fresh("build/review-fixtures", "build/review-fixtures/src",
    "tests/review/fixtures/bats.toml", "build/review-fixtures/bats.toml",
    "tests/review/fixtures/bats.lock", "build/review-fixtures/bats.lock",
    "tests/review/fixtures/src/lib.bats", "build/review-fixtures/src/lib.bats")
  && _made("build/review-fixtures/tests/static/reject/shade-of-a-number")
  && _copied("tests/review/fixtures/tests/static/reject/shade-of-a-number/file",
    "build/review-fixtures/tests/static/reject/shade-of-a-number/file")
  && _copied("tests/review/fixtures/tests/static/reject/shade-of-a-number/before",
    "build/review-fixtures/tests/static/reject/shade-of-a-number/before")
  && _copied("tests/review/fixtures/tests/static/reject/shade-of-a-number/snippet.bats",
    "build/review-fixtures/tests/static/reject/shade-of-a-number/snippet.bats")
  && _copied("tests/review/fixtures/tests/static/reject/shade-of-a-number/expect",
    "build/review-fixtures/tests/static/reject/shade-of-a-number/expect")

(* build/review-fixtures fresh, with its reject fixture's expect made wrong ("x"), so bats
   fixtures tests/static fails with no change *)
fn _fixtures_failing (): bool =
  _fixtures_fresh() && _removed("build/review-fixtures/tests/static/reject/shade-of-a-number/expect")
  && _written("build/review-fixtures/tests/static/reject/shade-of-a-number/expect", _rope_of("x\n"))

(* The verdict as a number: 0 passed, 1 failed, 2 not judged *)
fn _verdict_number (judged: verdict): int =
  case+ judged of
  | Passed() => 0
  | Failed() => 1
  | Not_judged() => 2
  | Timed_out() => 3

(* Whether verdict_of judges an exit with the status as the number (_verdict_number) *)
fn _exit_verdict_is (status: int, number: int): bool =
  _verdict_number(verdict_of($R.ok($P.run_exit_mk(status, $B.sized_rope_create(), $B.sized_rope_create())))) = number

$UNITTEST.run begin

(* the bodies that pass: no finding *)
fn test_passing_bodies_have_no_finding (): bool =
  _fixture_is("tests/bodies/pass-fixes.body", _head(), _test_phrases(), 0, "")
  && _fixture_is("tests/bodies/pass-fixes-other-repository.body", _head(), _test_phrases(), 0, "")
  && _fixture_is("tests/bodies/pass-robot-footer.body", _head(), _test_phrases(), 0, "")
  && _fixture_is("tests/bodies/pass-crlf.body", _head(), _test_phrases(), 0, "")
  && _fixture_is("tests/bodies/pass-session-url-line.body", _head(), _test_phrases(), 0, "")
  && _fixture_is("tests/bodies/pass-session-url-footer.body", _head(), _test_phrases(), 0, "")

(* first-line: Refs for Fixes, in either spelling of the ticket *)
fn test_refs_instead_of_fixes_is_refused (): bool =
  _fixture_is("tests/bodies/fail-refs.body", _head(), _test_phrases(), 1,
    "PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\n")
  && _fixture_is("tests/bodies/fail-refs-other-repository.body", _head(), _test_phrases(), 1,
    "PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\n")

(* one-ticket: a second ticket *)
fn test_two_tickets_are_refused (): bool =
  _fixture_is("tests/bodies/fail-two-tickets.body", _head(), _test_phrases(), 1,
    "PR body: Fixes names more than one ticket; one ticket, one PR, and a dependency is its own ticket and PR (one-ticket)\n")

(* head: no Head line, and a Head line that is not the head *)
fn test_head_line_is_there_and_is_the_head (): bool =
  _fixture_is("tests/bodies/fail-no-head.body", _head(), _test_phrases(), 1,
    "PR body: no line Head: <the commit SHA>; the body names the head it describes (head)\n")
  && _fixture_is("tests/bodies/fail-head-differs.body", _head(), _test_phrases(), 1,
    "PR body: it describes head fedcba9876543210fedcba9876543210fedcba98 but the head is 0123456789abcdef0123456789abcdef01234567; rewrite the body for the head (head)\n")
  && _fixture_is("tests/bodies/pass-fixes.body", "fedcba9876543210fedcba9876543210fedcba98", _test_phrases(), 1,
    "PR body: it describes head 0123456789abcdef0123456789abcdef01234567 but the head is fedcba9876543210fedcba9876543210fedcba98; rewrite the body for the head (head)\n")

(* evidence: the Evidence heading and a block of a command with its output *)
fn test_evidence_has_a_heading_and_a_command_block (): bool =
  _fixture_is("tests/bodies/fail-no-evidence.body", _head(), _test_phrases(), 1,
    "PR body: no Evidence heading; every claim has its command and raw output (evidence)\n")
  && _fixture_is("tests/bodies/fail-no-command-block.body", _head(), _test_phrases(), 2,
    "PR body: no fenced block that starts with $ <command> and holds its raw output (evidence)\nPR body:5: the Evidence has no block produced by `pitboss expand <template>` (expand)\n")

(* expand (#1003): an Evidence block typed by hand, not made by pitboss expand, is refused, and
   the finding names pitboss expand *)
fn test_evidence_block_typed_by_hand_is_refused (): bool =
  _fixture_is("tests/bodies/fail-evidence-typed.body", _head(), _test_phrases(), 1,
    "PR body:13: Evidence block not produced by `pitboss expand <template>`: its fence does not open with pitboss-expand sha256=<16 hex digits> (expand)\n")

(* expand: the control, written by pitboss expand from a template: a row of the Plan and one of
   the Execution (its \| read as |), each block with head=, and a block of the Plan that is not
   an Evidence block *)
fn test_evidence_block_expanded_passes (): bool =
  _fixture_is("tests/bodies/pass-expanded.body", _head(), _test_phrases(), 0, "")

(* expand: each fault of a block, one block each (made by pitboss expand, then changed): a tilde
   fence, a longer closing fence, no $ line, an output changed by hand, a command that is no row *)
fn test_evidence_block_faults_each_have_their_finding (): bool =
  _fixture_is("tests/bodies/fail-evidence-faults.body", _head(), _test_phrases(), 5,
    "PR body:13: Evidence block not produced by `pitboss expand <template>`: its fence does not open with pitboss-expand sha256=<16 hex digits> (expand)\nPR body:18: Evidence block not produced by `pitboss expand <template>`: it does not end with a fence of the backticks it opens with (expand)\nPR body:23: Evidence block not produced by `pitboss expand <template>`: its first line is not $ <command> (expand)\nPR body:28: Evidence block not produced by `pitboss expand <template>`: its contents do not have the sha256 its fence names (expand)\nPR body:33: Evidence block not produced by `pitboss expand <template>`: its $ line is not the command of a row of the Plan or the Execution (expand)\n")

(* expand: an Evidence section with no fenced block (prose only, the expanded block put under the
   Execution) is refused, naming pitboss expand *)
fn test_evidence_with_no_block_is_refused (): bool =
  _fixture_is("tests/bodies/fail-evidence-prose.body", _head(), _test_phrases(), 1,
    "PR body:18: the Evidence has no block produced by `pitboss expand <template>` (expand)\n")

(* expand: a block that starts with $ outside the Evidence (under the Execution) and that pitboss
   expand did not write is refused, naming pitboss expand *)
fn test_dollar_block_outside_the_evidence_is_refused (): bool =
  _fixture_is("tests/bodies/fail-dollar-block-outside.body", _head(), _test_phrases(), 1,
    "PR body:13: a $ block not produced by `pitboss expand <template>`: its fence does not open with pitboss-expand sha256=<16 hex digits> (expand)\n")

(* expand: an output that ends in a Unicode space Python's str.rstrip takes off (U+00A0, U+3000;
   then each of the 19 above ASCII, and U+200B, which is no white space and is kept), written by
   pitboss expand, has the digest of its fence *)
fn test_evidence_block_ending_in_unicode_space_passes (): bool =
  _fixture_is("tests/bodies/pass-unicode-space.body", _head(), _test_phrases(), 0, "")
  && _fixture_is("tests/bodies/pass-unicode-space-every.body", _head(), _test_phrases(), 0, "")

(* expand (#1201, keyword: text-lint command column): under a header that names a Command cell, a
   row's command is the code span of that cell, not the first of the row; a code span in the
   description before it (quire#1432) is no command, and a bar escaped there splits no cell. A
   header with Command first is read the same *)
fn test_command_is_the_command_column (): bool =
  _fixture_is("tests/bodies/pass-command-column.body", _head(), _test_phrases(), 0, "")
  && _body_is("Fixes #1\nHead: 0123456789abcdef0123456789abcdef01234567\n## Plan\n| Row | What | Command |\n|---|---|---|\n| 1 | `echo text-lint` names it | `echo other` |\n## Evidence\n```pitboss-expand sha256=8f1bca13d795c3e1\n$ echo text-lint\ntext-lint\n```\n", 1, "PR body:8: Evidence block not produced by `pitboss expand <template>`: its $ line is not the command of a row of the Plan or the Execution (expand)\n")
  && _body_is("Fixes #1\nHead: 0123456789abcdef0123456789abcdef01234567\n## Plan\n| Command | Seconds |\n|---|---|\n| `echo text-lint` | 0 |\n## Evidence\n```pitboss-expand sha256=8f1bca13d795c3e1\n$ echo text-lint\ntext-lint\n```\n", 0, "")
  && _body_is("Fixes #1\r\nHead: 0123456789abcdef0123456789abcdef01234567\r\n## Plan\r\n| Row | What | Command |\r\n|---|---|---|\r\n| 1 | `text-lint` names it | `echo text-lint` |\r\n## Evidence\r\n```pitboss-expand sha256=8f1bca13d795c3e1\r\n$ echo text-lint\r\ntext-lint\r\n```\r\n", 0, "")
  && _body_is("Fixes #1\r\nHead: 0123456789abcdef0123456789abcdef01234567\r\n## Plan\r\n| Row | What | Command |\r\n|---|---|---|\r\n| 1 | `echo text-lint` names it | `echo other` |\r\n## Evidence\r\n```pitboss-expand sha256=8f1bca13d795c3e1\r\n$ echo text-lint\r\ntext-lint\r\n```\r\n", 1, "PR body:8: Evidence block not produced by `pitboss expand <template>`: its $ line is not the command of a row of the Plan or the Execution (expand)\n")

(* expand: a block with no head= passes; a head= of other than 40 hex digits and a block that is
   never closed are refused; a CR LF body has the digest of its LF form *)
fn test_evidence_block_edges (): bool =
  _body_is("Fixes #1\nHead: 0123456789abcdef0123456789abcdef01234567\n## Plan\n| 1 | `echo text-lint` |\n## Evidence\n```pitboss-expand sha256=8f1bca13d795c3e1\n$ echo text-lint\ntext-lint\n```\n", 0, "")
  && _body_is("Fixes #1\nHead: 0123456789abcdef0123456789abcdef01234567\n## Plan\n| 1 | `echo text-lint` |\n## Evidence\n```pitboss-expand sha256=8f1bca13d795c3e1 head=fb52c71\n$ echo text-lint\ntext-lint\n```\n", 1, "PR body:6: Evidence block not produced by `pitboss expand <template>`: its fence does not open with pitboss-expand sha256=<16 hex digits> (expand)\n")
  && _body_is("Fixes #1\nHead: 0123456789abcdef0123456789abcdef01234567\n## Plan\n| 1 | `echo text-lint` |\n## Evidence\n```pitboss-expand sha256=8f1bca13d795c3e1\n$ echo text-lint\ntext-lint\n", 1, "PR body:6: Evidence block not produced by `pitboss expand <template>`: it does not end with a fence of the backticks it opens with (expand)\n")
  && _body_is("Fixes #1\r\nHead: 0123456789abcdef0123456789abcdef01234567\r\n## Plan\r\n| 1 | `echo text-lint` |\r\n## Evidence\r\n```pitboss-expand sha256=8f1bca13d795c3e1\r\n$ echo text-lint\r\ntext-lint\r\n```\r\n", 0, "")

(* #615: a footer is not text-lint's business: a body with no footer, one footer, a footer with the
   session URL or two footers has no finding, in text_lint body (the fixtures) *)
fn test_footer_is_not_checked (): bool =
  _fixture_is("tests/bodies/pass-no-footer.body", _head(), _test_phrases(), 0, "")
  && _fixture_is("tests/bodies/pass-fixes.body", _head(), _test_phrases(), 0, "")
  && _fixture_is("tests/bodies/pass-session-url-footer.body", _head(), _test_phrases(), 0, "")
  && _fixture_is("tests/bodies/pass-two-footers.body", _head(), _test_phrases(), 0, "")

(* phrases: a phrase of a phrases file is refused with its place, label and reason, a body
   without it passes, and a line of another form is a finding of its own *)
fn test_phrases_of_the_file_are_refused (): bool =
  _fixture_is("tests/bodies/fail-phrase.body", _head(), _test_phrases(), 1,
    "PR body:16: example: a refused phrase (tools/text-lint/phrases.txt line 2): Do not write it.\n")
  && _fixture_is("tests/bodies/fail-phrase.body", _head(), "tests/bodies/none.txt", 0, "")
  && _fixture_is("tests/bodies/pass-fixes.body", _head(), "phrases.txt", 0, "")
  && (_hits("a\tb\n", "b") = 1)
  && (_hits("# a comment\n\n", "b") = 0)

(* phrases: the patterns of the phrases that were regular expressions, each kind with its fixture
   body, found at the line of the body they are on, with the label of the file's line *)
fn test_regular_expression_phrases_have_fixtures (): bool =
  _fixture_starts("tests/bodies/fail-phrase-narrowing.body", "PR body:5: narrowing: a refused phrase")
  && _fixture_starts("tests/bodies/fail-phrase-refs.body", "PR body:5: refs: a refused phrase")
  && _fixture_starts("tests/bodies/fail-phrase-half-done.body", "PR body:5: half-done: a refused phrase")
  && _fixture_starts("tests/bodies/fail-phrase-rerun.body", "PR body:5: rerun: a refused phrase")
  && _fixture_starts("tests/bodies/fail-phrase-unverified.body", "PR body:5: unverified: a refused phrase")
  && _fixture_starts("tests/bodies/fail-phrase-waiting.body", "PR body:5: waiting: a refused phrase")
  && _fixture_starts("tests/bodies/fail-phrase-alternative.body", "PR body:5: alternative: a refused phrase")
  && _fixture_starts("tests/bodies/fail-phrase-waiting-go.body", "PR body:5: waiting-go: a refused phrase")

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
  _fixture_is("tests/bodies/fail-empty.body", _head(), _test_phrases(), 3,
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
  _body_is("Fixes #1\n#evidence\n~~~\n$ x\n~~~\n", 2, "PR body: no line Head: <the commit SHA>; the body names the head it describes (head)\nPR body:3: Evidence block not produced by `pitboss expand <template>`: its fence does not open with pitboss-expand sha256=<16 hex digits> (expand)\n")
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
   findings (first-line, one-ticket, head, evidence, expand) has the very same findings with the
   URL line at the start, in the middle and at the end, with the session suffix on the footer
   links, and with all of them (the expand finding names the line of its block, which a URL line
   before it moves) *)
fn test_session_url_changes_no_finding_of_a_bad_body (): bool =
  _body_is("Refs #1\nFixes #2\nFixes #3\n\nHead: fedcba9876543210fedcba9876543210fedcba98\n\n## Evidence\n\n```\nno command here\n```\n\n---\n_Generated by [Claude Code](https://claude.ai/code)_\n_Generated by [Claude Code](https://claude.ai/code)_\n", 5, "PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\nPR body: Fixes names more than one ticket; one ticket, one PR, and a dependency is its own ticket and PR (one-ticket)\nPR body: it describes head fedcba9876543210fedcba9876543210fedcba98 but the head is 0123456789abcdef0123456789abcdef01234567; rewrite the body for the head (head)\nPR body: no fenced block that starts with $ <command> and holds its raw output (evidence)\nPR body:9: Evidence block not produced by `pitboss expand <template>`: its fence does not open with pitboss-expand sha256=<16 hex digits> (expand)\n")
  && _body_is("Refs #1\nFixes #2\nFixes #3\n\nHead: fedcba9876543210fedcba9876543210fedcba98\n\nhttps://claude.ai/code/session_019S9ERgGHxM2KKvV9YNQ7ek\n## Evidence\n\n```\nno command here\n```\n\n---\n_Generated by [Claude Code](https://claude.ai/code)_\n_Generated by [Claude Code](https://claude.ai/code)_\n", 5, "PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\nPR body: Fixes names more than one ticket; one ticket, one PR, and a dependency is its own ticket and PR (one-ticket)\nPR body: it describes head fedcba9876543210fedcba9876543210fedcba98 but the head is 0123456789abcdef0123456789abcdef01234567; rewrite the body for the head (head)\nPR body: no fenced block that starts with $ <command> and holds its raw output (evidence)\nPR body:10: Evidence block not produced by `pitboss expand <template>`: its fence does not open with pitboss-expand sha256=<16 hex digits> (expand)\n")
  && _body_is("Refs #1\nFixes #2\nFixes #3\n\nHead: fedcba9876543210fedcba9876543210fedcba98\n\nhttps://claude.ai/code/session_019S9ERgGHxM2KKvV9YNQ7ek\n\n## Evidence\n\n```\nno command here\n```\n\n---\n_Generated by [Claude Code](https://claude.ai/code)_\n_Generated by [Claude Code](https://claude.ai/code)_\n", 5, "PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\nPR body: Fixes names more than one ticket; one ticket, one PR, and a dependency is its own ticket and PR (one-ticket)\nPR body: it describes head fedcba9876543210fedcba9876543210fedcba98 but the head is 0123456789abcdef0123456789abcdef01234567; rewrite the body for the head (head)\nPR body: no fenced block that starts with $ <command> and holds its raw output (evidence)\nPR body:11: Evidence block not produced by `pitboss expand <template>`: its fence does not open with pitboss-expand sha256=<16 hex digits> (expand)\n")
  && _body_is("Refs #1\nFixes #2\nFixes #3\n\nHead: fedcba9876543210fedcba9876543210fedcba98\n\n## Evidence\n\n```\nno command here\n```\n\n---\n_Generated by [Claude Code](https://claude.ai/code)_\n_Generated by [Claude Code](https://claude.ai/code)_\n\nhttps://claude.ai/code/session_019S9ERgGHxM2KKvV9YNQ7ek\n", 5, "PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\nPR body: Fixes names more than one ticket; one ticket, one PR, and a dependency is its own ticket and PR (one-ticket)\nPR body: it describes head fedcba9876543210fedcba9876543210fedcba98 but the head is 0123456789abcdef0123456789abcdef01234567; rewrite the body for the head (head)\nPR body: no fenced block that starts with $ <command> and holds its raw output (evidence)\nPR body:9: Evidence block not produced by `pitboss expand <template>`: its fence does not open with pitboss-expand sha256=<16 hex digits> (expand)\n")
  && _body_is("Refs #1\nFixes #2\nFixes #3\n\nHead: fedcba9876543210fedcba9876543210fedcba98\n\n## Evidence\n\n```\nno command here\n```\n\n---\n_Generated by [Claude Code](https://claude.ai/code/session_019S9ERgGHxM2KKvV9YNQ7ek)_\n_Generated by [Claude Code](https://claude.ai/code/session_019S9ERgGHxM2KKvV9YNQ7ek)_\n", 5, "PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\nPR body: Fixes names more than one ticket; one ticket, one PR, and a dependency is its own ticket and PR (one-ticket)\nPR body: it describes head fedcba9876543210fedcba9876543210fedcba98 but the head is 0123456789abcdef0123456789abcdef01234567; rewrite the body for the head (head)\nPR body: no fenced block that starts with $ <command> and holds its raw output (evidence)\nPR body:9: Evidence block not produced by `pitboss expand <template>`: its fence does not open with pitboss-expand sha256=<16 hex digits> (expand)\n")
  && _body_is("Refs #1\nFixes #2\nFixes #3\n\nHead: fedcba9876543210fedcba9876543210fedcba98\n\nhttps://claude.ai/code/session_019S9ERgGHxM2KKvV9YNQ7ek\nhttps://claude.ai/code/session_019S9ERgGHxM2KKvV9YNQ7ek\n\n## Evidence\n\n```\nno command here\n```\n\n---\n_Generated by [Claude Code](https://claude.ai/code/session_019S9ERgGHxM2KKvV9YNQ7ek)_\n_Generated by [Claude Code](https://claude.ai/code/session_019S9ERgGHxM2KKvV9YNQ7ek)_\n\nhttps://claude.ai/code/session_019S9ERgGHxM2KKvV9YNQ7ek\n", 5, "PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\nPR body: Fixes names more than one ticket; one ticket, one PR, and a dependency is its own ticket and PR (one-ticket)\nPR body: it describes head fedcba9876543210fedcba9876543210fedcba98 but the head is 0123456789abcdef0123456789abcdef01234567; rewrite the body for the head (head)\nPR body: no fenced block that starts with $ <command> and holds its raw output (evidence)\nPR body:12: Evidence block not produced by `pitboss expand <template>`: its fence does not open with pitboss-expand sha256=<16 hex digits> (expand)\n")

(* the phrases check: the same finding, at its place, with the URL line after it and before it (the
   line is then the body's true line), and with the session suffix on the footer link *)
fn test_session_url_changes_no_phrase_finding (): bool =
  _fixture_is("tests/bodies/fail-phrase-session-url-end.body", _head(), _test_phrases(), 1,
    "PR body:16: example: a refused phrase (tools/text-lint/phrases.txt line 2): Do not write it.\n")
  && _fixture_is("tests/bodies/fail-phrase-session-url-middle.body", _head(), _test_phrases(), 1,
    "PR body:18: example: a refused phrase (tools/text-lint/phrases.txt line 2): Do not write it.\n")
  && _fixture_is("tests/bodies/fail-phrase-session-url-footer.body", _head(), _test_phrases(), 1,
    "PR body:16: example: a refused phrase (tools/text-lint/phrases.txt line 2): Do not write it.\n")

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

(* the other forms of on:, a reusable workflow that names its callers' event or does not (#538), and the base copy *)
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
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-workflow-call-no-comment.diff", 1,
    "PR body: .github/workflows/grown.yml runs from the default branch on its trigger workflow_call: cite its job URL in bats-lang/relock-scratch (scratch-run)\n")
  && _gated_is("tests/events/gated-no-url.json", "tests/gated/changes-added-workflow-call-called-on-pull-request.diff", 0, "")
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
  run_ok("git",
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
    run_ok("rm", $L.list_vt_cons(text_argument("-rf"), $L.list_vt_cons(text_argument("build/text-lint-changes-test"), $L.list_vt_nil())))
    && run_ok("mkdir", $L.list_vt_cons(text_argument("-p"),
         $L.list_vt_cons(text_argument("build/text-lint-changes-test/base/.github/workflows"), $L.list_vt_nil())))
    && run_ok("git", $L.list_vt_cons(text_argument("init"), $L.list_vt_cons(text_argument("-q"),
         $L.list_vt_cons(text_argument("build/text-lint-changes-test/base"), $L.list_vt_nil()))))
    && _planted_file("base", ".github/workflows/pull.yml", "name: pull\non: pull_request\n")
    && _planted_file("base", ".github/workflows/main.yml", "name: main\non: pull_request\n")
    && _planted_file("base", "README", "the planted repository\n")
    && _planted_commit("base")
    && run_ok("git", $L.list_vt_cons(text_argument("clone"), $L.list_vt_cons(text_argument("-q"),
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

(* The text_lint binary run with the arguments in the directory (a string, from tools/text-lint): its
   answer. The directory is bytes with a zero after them, the zero proved in the array's own cells. *)
fn _text_lint_in {directory_len:nat | directory_len < 524288}
  (directory: string directory_len, arguments: $L.listv($P.arg_entry)): $R.result($P.run_exit, $P.run_directory_failure) = let
  var text : $B.builder(0) = $B.create()
  val () = $B.bput(text, directory)
  val () = $B.put_char(text, 0)
  val @(byte_array, length) = $B.to_arr(text)
  val (cells | cell_array) = $A.barr_of_arr(byte_array)
  val (set | cell_array) = $A.barr_set(cell_array, length - 1, 0)
  prval length_ok = $A.setc_len(set, cells)
  prval nul_ok = $A.setc_nth_same(set)
  prval nul = $P.NUL_mk(length_ok, nul_ok)
  val @(frozen, view) = $A.barr_freeze(cell_array)
  val answer = $P.run_status_in_directory_proved(nul | "../../dist/debug/text_lint", view, 524288, arguments)
  val () = $A.cborrow_drop(frozen, view)
  val () = $A.barr_free($A.barr_thaw(frozen))
in answer end

(* #935: the binary says on standard error that git could not be started and that the changes file
   was not written, and exits 1. dist/debug/text_lint (made by bats build) runs through env with a
   PATH that holds no git; git never starts, so its five arguments are any text under build/ and no
   repository is needed. The first lines are process's one message for a run that could not start
   (the command, errno 2, its standard error, the step to take) *)
fn test_changes_says_on_standard_error_that_git_could_not_be_started (): bool =
  case+ $P.run_status("env",
    $L.list_vt_cons(text_argument("PATH=/text-lint-test-no-such-directory"),
    $L.list_vt_cons(text_argument("dist/debug/text_lint"),
    $L.list_vt_cons(text_argument("changes"),
    $L.list_vt_cons(text_argument("build/text-lint-no-git-base"),
    $L.list_vt_cons(text_argument("build/text-lint-no-git-head"),
    $L.list_vt_cons(text_argument("build/text-lint-no-git-base-commit"),
    $L.list_vt_cons(text_argument("build/text-lint-no-git-head-commit"),
    $L.list_vt_cons(text_argument("build/text-lint-no-git.diff"), $L.list_vt_nil()))))))))) of
  | ~$R.ok(~$P.run_exit_mk(status, output, error_text)) => let
      val () = discard_rope(output)
      val () = if status = 1 then () else println! ("dist/debug/text_lint exited with status ", status, " and it was to exit with status 1")
      val same = _rope_is(error_text, "git -C build/text-lint-no-git-base fetch --quiet --no-tags build/text-lint-no-git-head HEAD failed: could not be started, errno 2 (No such file or directory)\nit wrote nothing to standard error\nnext step: check that the program is installed, executable and on PATH\ntext-lint: the changes file was not written (the message above says why)\n")
    in status = 1 && same end
  | ~$R.err(failure) => let
      val () = discard_rope($P.run_failure_message(failure))
    in false end

(* #937, #949, review: a step that could not be started says so on standard error (timeout's status
   126: the unrunnable fixture's tests/static/run.sh is not executable, which timeout runs), and the
   check stops with status 1. A directory the child could not enter is the other cause of a step not
   judged, printed by process's message in verdict_of. *)
fn test_review_says_on_standard_error_that_a_step_could_not_be_started (): bool =
  case+ _text_lint_in("tests/review", $L.list_vt_cons(text_argument("mutants"),
    $L.list_vt_cons(text_argument("unrunnable.diff"),
    $L.list_vt_cons(text_argument("../../../../.."), $L.list_vt_nil())))) of
  | ~$R.ok(~$P.run_exit_mk(status, output, error_text)) => let
      val () = discard_rope(output)
      val same = _rope_is(error_text, "timeout could not run the step (exit status 126): check that the program is installed, executable and on PATH\n")
    in status = 1 && same end
  | ~$R.err(failure) => let
      val () = discard_rope($P.run_directory_failure_message(failure))
    in false end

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

(* #1213 (keyword: text-lint tail calls): reporting on a file of 4000 one-line definitions and a
   default arm after 80000 groups, the debug binary in build/review-deep under a stack of 8 MB, ends
   with the one finding (status 1) and no signal (a call for each token, and for each group before
   the arm, overflowed it) *)
fn test_review_reports_a_long_file_in_a_stack_of_8_mb (): bool =
  _deep_made()
  && _lint_in_stack_of_8_mb("build/review-deep", "build/review-deep/lint.out", "build/review-deep/lint.err",
       $L.list_vt_cons(text_argument("reporting"), $L.list_vt_cons(text_argument("changes.diff"), $L.list_vt_nil())), 1,
       "src/lib.bats:4002: a match of constructors has a default arm (_ or a name alone), so a constructor added later is handled without being named: match each constructor by name\n")

(* #1219 (keyword: text-lint tail calls): a body of 524288 newlines, the most text-lint reads, is
   linted in a stack of 8 MB: its findings, and no signal (the expand check, a call for each line,
   overflowed it) *)
fn test_body_of_newlines_is_linted_in_a_stack_of_8_mb (): bool =
  _newlines_made()
  && _lint_in_stack_of_8_mb("build/lint-newlines", "build/lint-newlines/lint.out", "build/lint-newlines/lint.err",
       $L.list_vt_cons(text_argument("body"),
       $L.list_vt_cons(text_argument("body"), $L.list_vt_cons(text_argument(_head()), $L.list_vt_nil()))), 1,
       "PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\nPR body: no line Head: <the commit SHA>; the body names the head it describes (head)\nPR body: no Evidence heading; every claim has its command and raw output (evidence)\n")

(* #1219 (keyword: text-lint tail calls): reporting on a source of 524288 bytes whose added default
   arm comes after 262115 groups, in a group, finds the match it is in, in a stack of 8 MB (the
   owner of the arm, a call for each group, overflowed it); the match of an arm after a closer of
   no group is the one the scan was in at the closer *)
fn test_review_finds_the_owner_after_many_groups_in_a_stack_of_8_mb (): bool =
  _groups_made()
  && _lint_in_stack_of_8_mb("build/review-groups", "build/review-groups/lint.out", "build/review-groups/lint.err",
       $L.list_vt_cons(text_argument("reporting"),
       $L.list_vt_cons(text_argument("changes.diff"), $L.list_vt_nil())), 1,
       "src/lib.bats:4: a match of constructors has a default arm (_ or a name alone), so a constructor added later is handled without being named: match each constructor by name\nsrc/stray.bats:4: a match of constructors has a default arm (_ or a name alone), so a constructor added later is handled without being named: match each constructor by name\n")

(* The arms, the last first, as the start of each pattern and the stop of each body, a space after
   each *)
fun _arms_text {len:nat}{count:nat} .<count>. (out: !$B.sized_rope, arms: arms(len, count)): void =
  case+ arms of
  | ~Arms_end() => ()
  | ~Arms_more(pattern_start, _, _, body_stop, _, _, rest) => let
      val () = put_number(out, pattern_start)
      val () = $B.sized_rope_bput(out, "/")
      val () = put_number(out, body_stop)
      val () = $B.sized_rope_bput(out, " ")
    in _arms_text(out, rest) end

(* The arms arms_of reads in the text, written by _arms_text *)
fn _arms_of_text {text_len:nat | text_len < 4096} (text: string text_len): $B.sized_rope = let
  val @(array, len) = _text(text)
  val @(frozen, view) = $A.freeze<byte>(array)
  val out = $B.sized_rope_create()
  val () = _arms_text(out, arms_of(view, len))
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in out end

(* Whether arms_of reads the arms in the text, as _arms_text writes them *)
fn _arms_are {text_len,expected_len:nat | text_len < 4096} (text: string text_len, expected: string expected_len)
  : bool = let
  val same = _rope_is(_arms_of_text(text), expected)
  val () = if same then () else let
    val () = print! ("the arms of ", text, " are ")
    val () = print_rope(_arms_of_text(text))
  in println! (", not ", expected) end
in same end

(* #1219 (keyword: text-lint tail calls): the mutants check of a source of 524288 bytes of cases
   nested 30839 deep reads their arms in a stack of 8 MB, and judges none, each a default one (the
   arms of a match, a call for each nested one, overflowed it); and when a match nested in a group
   or after an if of an arm's body ends, the scan of the outer match goes on at the depth and the ifs
   it had, so its next arm is read and the body before it ends where it did *)
fn test_review_reads_the_arms_of_deeply_nested_cases_in_a_stack_of_8_mb (): bool =
  _arms_are("val x = case y of\n  | A() => f(case b of | X() => 1 | Y() => 2)\n  | _ => 0\n", "21/63 67/74 42/51 53/62 ")
  && _arms_are("val x = case y of\n  | A() => if c then case b of | X() => 1 | Y() => 2 else 0\n  | _ => 0\n",
       "21/77 81/88 50/59 61/70 ")
  && _nested_made()
  && _lint_in_stack_of_8_mb("build/review-nested", "build/review-nested/lint.out", "build/review-nested/lint.err",
       $L.list_vt_cons(text_argument("mutants"),
       $L.list_vt_cons(text_argument("changes.diff"), $L.list_vt_cons(text_argument("../../../.."),
       $L.list_vt_nil()))), 0, "ok\n")

(* The owner owner_of answers for the arm whose | is at target of the text *)
fn _owner_is {text_len:nat | text_len < 4096} (text: string text_len, target: int, expected: int): bool = let
  val @(array, len) = _text(text)
  val @(frozen, view) = $A.freeze<byte>(array)
  val owner = owner_of(view, len, target)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
  val () = if owner = expected then () else println! ("the owner of the arm at ", target, " of ", text, " is ", owner)
in owner = expected end

(* #1213 (keyword: text-lint tail calls): owner_of answers the case of the nesting the arm is in, the
   case before a group that closed, and the case before a closer of no nesting, where it stops *)
fn test_owner_of_follows_the_nestings (): bool =
  _owner_is("( case+ k of | A() => 1 | _ => 0 )", 24, 2)
  && _owner_is("case+ k of | A() => (1) | _ => 0", 24, 0)
  && _owner_is("case+ k of | A() => 1 ) case+ j of | _ => 0", 35, 0)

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
    "failing: the package's tests fail with no change: bats test fails in it: run it there and fix what it says first\n")

(* #940, mutants: in a fresh copy of tests/review/release, its arm with its words changed
   type-checks (bats check passes) and does not build (bats build fails): never built, not caught *)
fn test_review_says_a_change_that_does_not_build (): bool =
  _fresh("build/review-release", "build/review-release/src/bin",
    "tests/review/release/bats.toml", "build/review-release/bats.toml",
    "tests/review/release/bats.lock", "build/review-release/bats.lock",
    "tests/review/release/src/bin/release.bats", "build/review-release/src/bin/release.bats")
  && _review_is(Check_mutants(), "tests/review/release.diff", ".", ".", "../../../..", 1, true,
    "build/review-release/src/bin/release.bats:20: the package does not build with this arm's handling its words changed (a letter of each string in the other case): move the arm's handling to a function it calls, which a stop can replace\n")

(* #949, test selection: the arm of shade_name changed fails test_shade_name_is_light, which the
   name of the definition selects, so it is caught before test_light_is_labeled, which waits an
   hour once the arm is changed, is run; with all the tests run, that wait is a finding *)
fn test_review_runs_the_tests_of_the_definition_first (): bool =
  _fresh("build/review-waiting", "build/review-waiting/src",
    "tests/review/waiting/bats.toml", "build/review-waiting/bats.toml",
    "tests/review/waiting/bats.lock", "build/review-waiting/bats.lock",
    "tests/review/waiting/src/lib.bats", "build/review-waiting/src/lib.bats")
  && _review_within(45, Check_mutants(), "tests/review/selected.diff", ".", ".", "../../../..", 0, true,
    "build/review-waiting/src/lib.bats:15: caught, with the arm's handling its words changed (a letter of each string in the other case)\n")

(* #949, test selection: the tests of the definition's name that pass (none are named shade_label
   here) do not end the judgment: all the tests are run, and the one that waits is a finding *)
fn test_review_runs_all_the_tests_when_the_selected_ones_pass (): bool =
  _fresh("build/review-waiting", "build/review-waiting/src",
    "tests/review/waiting/bats.toml", "build/review-waiting/bats.toml",
    "tests/review/waiting/bats.lock", "build/review-waiting/bats.lock",
    "tests/review/waiting/src/lib.bats", "build/review-waiting/src/lib.bats")
  && _review_within(45, Check_mutants(), "tests/review/waiting.diff", ".", ".", "../../../..", 1, true,
    "build/review-waiting/src/lib.bats:22: the run of bats test with this arm's handling its words changed (a letter of each string in the other case) did not end in 45 seconds, so it was stopped and the arm is not counted as caught: find what the arm's handling makes it wait for and make the test end without it\n")

(* #949, the timer: a package whose test waits an hour with no change is a finding about the
   package, with the step and the seconds, and no arm of it is changed *)
fn test_review_stops_a_package_run_that_does_not_end (): bool =
  _fresh("build/review-hanging", "build/review-hanging/src",
    "tests/review/hanging/bats.toml", "build/review-hanging/bats.toml",
    "tests/review/hanging/bats.lock", "build/review-hanging/bats.lock",
    "tests/review/hanging/src/lib.bats", "build/review-hanging/src/lib.bats")
  && _review_within(45, Check_mutants(), "tests/review/hanging.diff", ".", ".", "../../../..", 1, true,
    "build/review-hanging: the run of bats test with no change did not end in 45 seconds, so it was stopped: run it in the package and fix what makes it wait\n")

(* #940, mutants: a tests/static/run.sh that is not executable cannot be started (EACCES): the
   run is not judged, its line is on standard error, and the check stops *)
fn test_review_stops_at_a_run_it_cannot_judge (): bool =
  _review_is(Check_mutants(), "tests/review/unrunnable.diff", "tests/review", "../..", "../../../../..", 0, false, "")

(* #1042, mutants: in a fresh copy of tests/review/fixtures, a library whose tests/static holds bats
   fixtures and no run.sh, the arm of Light replaced by a stop passes bats check and bats test (it
   has none) and fails its reject fixture, whose snippet makes the stop an error of shade_of too:
   bats fixtures tests/static is run, as package-check.yml runs it, and the arm is caught *)
fn test_review_runs_the_fixtures_of_a_package_with_no_run_script (): bool =
  _fixtures_fresh()
  && _review_is(Check_mutants(), "tests/review/fixtures.diff", ".", ".", "../../../..", 0, true,
    "build/review-fixtures/src/lib.bats:15: caught, with the arm's handling replaced by a stop (exit 97)\n")

(* #1042, mutants: the same package with its fixture's expect made wrong fails bats fixtures
   tests/static with no change, a finding that names that command; with a tests/static/run.sh beside
   the fixtures (a link to /bin/true), run.sh is run and the fixtures are not, as package-check.yml
   chooses, so the stop of the arm of Light passes every step and is a finding *)
fn test_review_runs_the_run_script_in_place_of_the_fixtures (): bool =
  _fixtures_failing()
  && _review_is(Check_mutants(), "tests/review/fixtures.diff", ".", ".", "../../../..", 1, true,
    "build/review-fixtures: the package's tests fail with no change: bats fixtures tests/static fails in it: run it there and fix what it says first\n")
  && _linked("/bin/true", "build/review-fixtures/tests/static/run.sh")
  && _review_is(Check_mutants(), "tests/review/fixtures.diff", ".", ".", "../../../..", 1, true,
    "build/review-fixtures/src/lib.bats:15: the tests pass with this arm's handling replaced by a stop (exit 97): add a test that fails without this arm's handling\n")

(* #940, mutants: build/review-removed's run with no change removes src/lib.bats (its
   tests/dynamic/run.sh is rm, given src/lib.bats as the repository, which a package with no
   dependency does not read): the change cannot be written over it, nor the file put back *)
fn test_review_says_a_file_it_cannot_write (): bool =
  _removed_made()
  && _review_is(Check_mutants(), "tests/review/removed.diff", ".", ".", "src/lib.bats", 2, false,
    "build/review-removed/src/lib.bats: a change could not be written over the file: make the file writable and run the check again\nbuild/review-removed/src/lib.bats: the file could not be put back after a change, so it holds the change now: put it back with git checkout before anything else\n")

(* Whether the workflow file at the path has the step of the mutants check (check 1) with a
   timeout-minutes of 120, as the line right after its name *)
fn _mutants_step_has_a_timeout {path_len:nat | path_len < 200} (path: string path_len): bool = let
  val @(read, array, used) = _file(path)
  val @(frozen, view) = $A.freeze<byte>(array)
  val found = contains_text(view, used, 0,
    "- name: Check that a test needs each changed arm (check 1)\n        timeout-minutes: 120\n")
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in read && found end

(* #949: the mutants step of tools-test.yml and of package-check.yml is bounded by its own
   timeout-minutes, not by the job's (GitHub's default of 360 minutes): 120, three times the 36 to 42
   minutes of the runs of #942 *)
fn test_the_mutants_step_of_each_workflow_has_a_timeout (): bool =
  _mutants_step_has_a_timeout("../../.github/workflows/tools-test.yml")
  && _mutants_step_has_a_timeout("../../.github/workflows/package-check.yml")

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
  && _finding_is(Mutant_timed_out(7, Words_mutant(), 0, 900),
    "tests/x.bats:7: the run of bats check with this arm's handling its words changed (a letter of each string in the other case) did not end in 900 seconds, so it was stopped and the arm is not counted as caught: find what the arm's handling makes it wait for and make the test end without it\n")
  && _finding_is(Mutant_timed_out(7, Stop_mutant(), 1, 5),
    "tests/x.bats:7: the run of bats build with this arm's handling replaced by a stop (exit 97) did not end in 5 seconds, so it was stopped and the arm is not counted as caught: find what the arm's handling makes it wait for and make the test end without it\n")
  && _finding_is(Mutant_timed_out(7, Stop_mutant(), 2, 5),
    "tests/x.bats:7: the run of bats test --filter with this arm's handling replaced by a stop (exit 97) did not end in 5 seconds, so it was stopped and the arm is not counted as caught: find what the arm's handling makes it wait for and make the test end without it\n")
  && _finding_is(Mutant_timed_out(7, Stop_mutant(), 3, 5),
    "tests/x.bats:7: the run of bats test with this arm's handling replaced by a stop (exit 97) did not end in 5 seconds, so it was stopped and the arm is not counted as caught: find what the arm's handling makes it wait for and make the test end without it\n")
  && _finding_is(Mutant_timed_out(7, Stop_mutant(), 4, 5),
    "tests/x.bats:7: the run of tests/static/run.sh with this arm's handling replaced by a stop (exit 97) did not end in 5 seconds, so it was stopped and the arm is not counted as caught: find what the arm's handling makes it wait for and make the test end without it\n")
  && _finding_is(Mutant_timed_out(7, Stop_mutant(), 5, 5),
    "tests/x.bats:7: the run of bats fixtures tests/static with this arm's handling replaced by a stop (exit 97) did not end in 5 seconds, so it was stopped and the arm is not counted as caught: find what the arm's handling makes it wait for and make the test end without it\n")
  && _finding_is(Mutant_timed_out(7, Stop_mutant(), 6, 5),
    "tests/x.bats:7: the run of tests/dynamic/run.sh with this arm's handling replaced by a stop (exit 97) did not end in 5 seconds, so it was stopped and the arm is not counted as caught: find what the arm's handling makes it wait for and make the test end without it\n")
  && _finding_is(Package_timed_out(0, 900),
    "tests/x.bats: the run of bats check with no change did not end in 900 seconds, so it was stopped: run it in the package and fix what makes it wait\n")
  && _finding_is(Package_not_built(),
    "tests/x.bats: the package does not build with no change: run bats check and bats build in it and fix what they say\n")
  && _finding_is(Package_tests_fail(Tests_unit()),
    "tests/x.bats: the package's tests fail with no change: bats test fails in it: run it there and fix what it says first\n")
  && _finding_is(Package_tests_fail(Tests_static_script()),
    "tests/x.bats: the package's tests fail with no change: tests/static/run.sh fails in it: run it there and fix what it says first\n")
  && _finding_is(Package_tests_fail(Tests_static_fixtures()),
    "tests/x.bats: the package's tests fail with no change: bats fixtures tests/static fails in it: run it there and fix what it says first\n")
  && _finding_is(Package_tests_fail(Tests_dynamic_script()),
    "tests/x.bats: the package's tests fail with no change: tests/dynamic/run.sh fails in it: run it there and fix what it says first\n")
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

(* #940, #949: the verdict of a run in a directory: an exit with status 0 passed, an exit with
   status 124 (timeout's, for a run it stopped) timed out, one with 125, 126 or 127 (timeout's own)
   was not judged, with a line on standard error, an exit with any other status failed (with no
   line: the run's output is not shown, so a line pointing at it would name nothing), and a directory the child could not enter is not judged, with process's message on
   standard error. The ends that are not an exit are process's, and its message says each. *)
fn test_review_judges_an_exit_by_its_status (): bool =
  _exit_verdict_is(0, 0)
  && _exit_verdict_is(1, 1)
  && _exit_verdict_is(123, 1)
  && _exit_verdict_is(124, 3)
  && _exit_verdict_is(125, 2)
  && _exit_verdict_is(126, 2)
  && _exit_verdict_is(127, 2)
  && _exit_verdict_is(128, 1)
  && _exit_verdict_is(255, 1)
  && _verdict_number(verdict_of($R.err($P.run_directory_failure_mk($B.sized_rope_create(), $B.sized_rope_create(),
       $P.run_directory_not_entered(2), $B.sized_rope_create())))) = 2

(* #937: run_ok for real runs: true, false, and a program found nowhere on PATH (not started, ENOENT,
   which process's message says on standard error) *)
fn test_run_ok_only_for_a_success (): bool =
  run_ok("true", $L.list_vt_nil())
  && ~run_ok("false", $L.list_vt_nil())
  && ~run_ok("text-lint-test-no-such-program", $L.list_vt_nil())

end
