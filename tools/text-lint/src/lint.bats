(* lint -- the form of a pull request body (bats-lang/repository-prototype#487).
   Keyword: text-lint rows.

   The checks are the ones of bats-lang/quire's tests/static/guidelines.py --pr-body, ported;
   a finding is one line of ASCII with no double quote, and ends with the name of its check:

     first-line   the first line is "Fixes #N" (or "Fixes owner/repo#N"): a pull request that
                  does not meet its Done-when as written is not opened as Refs
     one-ticket   every "Fixes <ticket>" of the body is the same ticket
     head         a line "Head: <commit SHA>" is there, and the last one is the head
     evidence     an Evidence heading, and a fenced block that starts with "$ <command>"
     expand       every fenced block of the Evidence is one pitboss expand wrote, and its
                  command is a row of the Plan or the Execution; the Evidence has a block; a
                  block elsewhere that starts with "$ " is one pitboss expand wrote (#1003)
     a footer is not checked (#615), and a session URL is ignored by every check (#559)
     phrases      none of the phrases of the phrases file (pattern.bats) is in the body

   Lines end with LF or CRLF. The body, the head and the phrases are texts in arrays. *)

#include "share/atspre_staload.hats"

#use array as A
#use builder as B
#use sha256 as S

staload "pattern.sats"
staload "support.sats"

fn _low (c: int): int = if c >= 65 && c <= 90 then c + 32 else c

(* The kinds of byte, in the order of their numbers: a word, a dot or a dash; a digit; a space
   or a tab; a lowercase hex digit; a word character (letter, digit, underscore); a number sign *)
fn _is_class (c: int, kind: int): bool =
  if kind = 0 then
    ((c >= 48 && c <= 57) || (c >= 65 && c <= 90) || (c >= 97 && c <= 122) || c = 95
     || c = 46 || c = 45)
  else if kind = 1 then (c >= 48 && c <= 57)
  else if kind = 2 then (c = 32 || c = 9)
  else if kind = 3 then ((c >= 48 && c <= 57) || (c >= 97 && c <= 102))
  else if kind = 4 then
    ((c >= 48 && c <= 57) || (c >= 65 && c <= 90) || (c >= 97 && c <= 122) || c = 95)
  else c = 35

(* The end of the run of bytes of the kind that starts at i *)
fun _run {l:agz}{n:pos}{limit:nat | limit <= n}{i:nat | i <= limit} .<limit - i>.
  (bytes: !$A.borrow(byte, l, n), limit: int limit, i: int i, kind: int)
  : [j:nat | i <= j; j <= limit] int j =
  if i >= limit then i
  else if _is_class(byte2int0($A.read<byte>(bytes, i)), kind) then
    _run(bytes, limit, i + 1, kind)
  else i

(* Whether the byte at i is the wanted one (false past the limit) *)
fn _is_at {l:agz}{n:pos}{limit:nat | limit <= n}{i:nat}
  (bytes: !$A.borrow(byte, l, n), limit: int limit, i: int i, wanted: int): bool =
  if i < limit then byte2int0($A.read<byte>(bytes, i)) = wanted else false

(* Whether the byte at i is of the kind (false past the limit) *)
fn _kind_at {l:agz}{n:pos}{limit:nat | limit <= n}{i:nat}
  (bytes: !$A.borrow(byte, l, n), limit: int limit, i: int i, kind: int): bool =
  if i < limit then _is_class(byte2int0($A.read<byte>(bytes, i)), kind) else false

fun _lit_at {l:agz}{n:pos}{limit:nat | limit <= n}{i:nat | i <= limit}{lit_len:nat}
  {at:nat | at <= lit_len} .<lit_len - at>.
  (bytes: !$A.borrow(byte, l, n), limit: int limit, i: int i, literal: string lit_len,
   lit_len: int lit_len, at: int at, ci: bool): bool =
  if at >= lit_len then true
  else if i >= limit then false
  else let
    val c = byte2int0($A.read<byte>(bytes, i))
    val folded = (if ci then _low(c) else c): int
  in
    if folded = char2int0(string_get_at(literal, at)) then
      _lit_at(bytes, limit, i + 1, literal, lit_len, at + 1, ci)
    else false
  end

(* Whether the text literal starts at i (a literal in lowercase when ci) *)
fn _starts {l:agz}{n:pos}{limit:nat | limit <= n}{i:nat | i <= limit}{lit_len:nat}
  (bytes: !$A.borrow(byte, l, n), limit: int limit, i: int i, literal: string lit_len,
   ci: bool): bool =
  _lit_at(bytes, limit, i, literal, g1u2i(string1_length(literal)), 0, ci)

(* The end of a line without its CR: raw is where the LF is (or the limit) *)
fn _trim_cr {l:agz}{n:pos}{start:nat}
  {raw:nat | start <= raw; raw <= n}
  (bytes: !$A.borrow(byte, l, n), start: int start, raw: int raw)
  : [stop:nat | start <= stop; stop <= raw] int stop =
  if raw > start then
    (if byte2int0($A.read<byte>(bytes, raw - 1)) = 13 then raw - 1 else raw)
  else raw

(* The start of the first line that is not blank, else the limit *)
fun _first_line {l:agz}{n:pos}{limit:nat | limit <= n}{start:nat | start <= limit}
  .<limit - start>.
  (bytes: !$A.borrow(byte, l, n), limit: int limit, start: int start)
  : [s:nat | s <= limit] int s =
  if start >= limit then limit
  else let
    val raw = find_byte(bytes, limit, start, 10)
    val stop = _trim_cr(bytes, start, raw)
    val blank_end = _run(bytes, stop, start, 2)
  in
    if blank_end >= stop then
      (if raw >= limit then limit else _first_line(bytes, limit, raw + 1))
    else start
  end

(* After "#", the end of its digits; fallback when there is none *)
fn _digits_after {l:agz}{n:pos}{limit:nat | limit <= n}{p:nat | p <= limit}{fallback:nat | fallback <= p}
  (bytes: !$A.borrow(byte, l, n), limit: int limit, p: int p, fallback: int fallback)
  : [e:nat | fallback <= e; e <= limit] int e = let
  val e = _run(bytes, limit, p, 1)
in if e > p then e else fallback end

(* The end of a ticket reference that starts at j: owner/repo#digits or #digits; j when it is
   none *)
fn _ref_end {l:agz}{n:pos}{limit:nat | limit <= n}{j:nat | j <= limit}
  (bytes: !$A.borrow(byte, l, n), limit: int limit, j: int j)
  : [e:nat | j <= e; e <= limit] int e = let
  val k = _run(bytes, limit, j, 0)
in
  if k > j then
    (if k >= limit then j
     else if ~_is_at(bytes, limit, k, 47) then j
     else let
       val m = _run(bytes, limit, k + 1, 0)
     in
       if m > k + 1 then
         (if m >= limit then j
          else if _is_at(bytes, limit, m, 35) then _digits_after(bytes, limit, m + 1, j)
          else j)
       else j
     end)
  else
    (if j >= limit then j
     else if _is_at(bytes, limit, j, 35) then _digits_after(bytes, limit, j + 1, j)
     else j)
end

(* "Fixes <ticket>" at i: the span of the ticket (empty when it is none) *)
fn _ticket_at {l:agz}{n:pos}{limit:nat | limit <= n}{i:nat | i <= limit}
  (bytes: !$A.borrow(byte, l, n), limit: int limit, i: int i)
  : [rs,re:nat | rs <= re; re <= limit] @(int rs, int re) =
  if i + 5 > limit then @(0, 0)
  else if ~_starts(bytes, limit, i, "fixes", true) then @(0, 0)
  else let
    val j = _run(bytes, limit, i + 5, 2)
  in
    if j <= i + 5 then @(0, 0)
    else let
      val e = _ref_end(bytes, limit, j)
    in if e <= j then @(0, 0) else @(j, e) end
  end

(* first-line: whether the first line starts with "Fixes <ticket>" *)
fn _first_line_fixes {l:agz}{n:pos}{limit:nat | limit <= n}
  (bytes: !$A.borrow(byte, l, n), limit: int limit): bool = let
  val s = _first_line(bytes, limit, 0)
in
  if s >= limit then false
  else let
    val @(rs, re) = _ticket_at(bytes, limit, s)
  in re > rs end
end

fun _ci_same {l:agz}{n:pos}{s1,s2,len:nat | s1 + len <= n; s2 + len <= n}{k:nat | k <= len}
  .<len - k>.
  (bytes: !$A.borrow(byte, l, n), s1: int s1, s2: int s2, len: int len, k: int k): bool =
  if k >= len then true
  else if _low(byte2int0($A.read<byte>(bytes, s1 + k)))
          = _low(byte2int0($A.read<byte>(bytes, s2 + k))) then
    _ci_same(bytes, s1, s2, len, k + 1)
  else false

fn _word_before {l:agz}{n:pos}{limit:nat | limit <= n}{i:nat | i <= limit}
  (bytes: !$A.borrow(byte, l, n), limit: int limit, i: int i): bool =
  if i <= 0 then false else _kind_at(bytes, limit, i - 1, 4)

(* one-ticket: whether a ticket named by "Fixes" anywhere in the body is not the first one named *)
fun _differs {l:agz}{n:pos}{limit:nat | limit <= n}{i:nat | i <= limit}
  {fs,fe:nat | fs <= fe; fe <= limit} .<limit - i>.
  (bytes: !$A.borrow(byte, l, n), limit: int limit, i: int i, fs: int fs, fe: int fe): bool =
  if i >= limit then false
  else if _word_before(bytes, limit, i) then _differs(bytes, limit, i + 1, fs, fe)
  else let
    val @(rs, re) = _ticket_at(bytes, limit, i)
  in
    if re <= rs then _differs(bytes, limit, i + 1, fs, fe)
    else if fe <= fs then _differs(bytes, limit, i + 1, rs, re)
    else if re - rs = fe - fs then
      (if _ci_same(bytes, rs, fs, re - rs, 0) then _differs(bytes, limit, i + 1, fs, fe)
       else true)
    else true
  end

(* head: the start of the digits of the last "Head:" line, else a negative number *)
fun _head_line {l:agz}{n:pos}{limit:nat | limit <= n}{start:nat | start <= limit}
  {last:int | last < 0 || (last >= 0 && last + 40 <= limit)} .<limit - start>.
  (bytes: !$A.borrow(byte, l, n), limit: int limit, start: int start, last: int last)
  : [s:int | s < 0 || (s >= 0 && s + 40 <= limit)] int s = let
  val raw = find_byte(bytes, limit, start, 10)
  val stop = _trim_cr(bytes, start, raw)
  val here = (if start + 5 <= stop then
    (if _starts(bytes, stop, start, "Head:", false) then let
       val j = _run(bytes, stop, start + 5, 2)
       val k = _run(bytes, stop, j, 3)
     in
       if k - j = 40 then (if _run(bytes, stop, k, 2) >= stop then j else last) else last
     end
     else last)
    else last): [s:int | s < 0 || (s >= 0 && s + 40 <= limit)] int s
in
  if raw >= limit then here else _head_line(bytes, limit, raw + 1, here)
end

(* evidence heading: a line of "#"s, blanks, then Evidence at a word edge *)
fn _is_heading {l:agz}{n:pos}{stop:nat | stop <= n}{start:nat | start <= stop}
  (bytes: !$A.borrow(byte, l, n), stop: int stop, start: int start): bool = let
  val h = _run(bytes, stop, start, 5)
in
  if h <= start then false
  else let
    val k = _run(bytes, stop, h, 2)
  in
    if k + 8 > stop then false
    else if _starts(bytes, stop, k, "evidence", true) then
      (if k + 8 = stop then true else ~_kind_at(bytes, stop, k + 8, 4))
    else false
  end
end

(* evidence: whether a heading is there and whether a line "$ ..." follows a fence line (the
   result says which of the heading and the command block is there) *)
fun _evidence {l:agz}{n:pos}{limit:nat | limit <= n}{start:nat | start <= limit}
  .<limit - start>.
  (bytes: !$A.borrow(byte, l, n), limit: int limit, start: int start, after_fence: bool,
   heading: bool, command: bool): int =
  if start >= limit then let
    val h = (if heading then 1 else 0): int
    val c = (if command then 2 else 0): int
  in h + c end
  else let
    val raw = find_byte(bytes, limit, start, 10)
    val stop = _trim_cr(bytes, start, raw)
    val is_heading = heading || _is_heading(bytes, stop, start)
    val is_command = command || (after_fence && _starts(bytes, stop, start, "$ ", false))
    val is_fence = _starts(bytes, stop, start, "```", false) || _starts(bytes, stop, start, "~~~", false)
  in
    if raw >= limit then _evidence(bytes, limit, limit, false, is_heading, is_command)
    else _evidence(bytes, limit, raw + 1, is_fence, is_heading, is_command)
  end

fun _rstrip {l:agz}{n:pos}{a:nat}{e:nat | a <= e; e <= n} .<e - a>.
  (bytes: !$A.borrow(byte, l, n), a: int a, e: int e): [x:nat | a <= x; x <= e] int x =
  if e <= a then a
  else if _is_class(byte2int0($A.read<byte>(bytes, e - 1)), 2) then _rstrip(bytes, a, e - 1)
  else e

fun _count_lf {l:agz}{n:pos}{limit:nat | limit <= n}{i:nat | i <= limit} .<limit - i>.
  (bytes: !$A.borrow(byte, l, n), limit: int limit, i: int i, count: int): int =
  if i >= limit then count
  else if byte2int0($A.read<byte>(bytes, i)) = 10 then _count_lf(bytes, limit, i + 1, count + 1)
  else _count_lf(bytes, limit, i + 1, count)

(* expand (bats-lang/repository-prototype#1003, keyword: text-lint expand): every fenced block of
   the Evidence section is one `pitboss expand <template>` wrote, read as dev-skill-up/pitboss
   reads it (src/pitboss/expansion.py block, src/pitboss/digests.py EXPANDED, text_digest and
   collapse): a fence of three or more backticks followed by pitboss-expand sha256=<16 hex digits>
   and optionally head=<40 hex digits>; the closing fence the same backticks; contents that start
   with "$ "; the first 16 hex digits of the SHA-256 of the contents, with CR LF and CR read as LF
   and the white space at the end taken off, are the fence's; and the command of the "$ " line is
   the command of a table row (_row_is) of the Plan or the Execution section (a line that starts with
   "## Plan" or "## Execution", up to the next line that starts with "## "), with \| read as |.
   The white space taken off is what Python's str.rstrip takes, read in UTF-8 (_white_end).
   The section runs from an Evidence heading to the next line that starts with "## "; a line inside
   a fenced block ends no section. An Evidence section with no fenced block is a finding of its
   own, and so is a block outside the Evidence that starts with "$ " (a command typed as evidence
   anywhere) or names pitboss-expand, when it is not one pitboss expand wrote; a block outside the
   Evidence that is neither (a fragment of code, a template) is not judged. The check reads the
   body as written, not the scrubbed copy: the digest is of the bytes pitboss wrote. *)

(* The end of the run of the byte wanted that starts at i *)
fun _run_of {l:agz}{n:pos}{limit:nat | limit <= n}{i:nat | i <= limit} .<limit - i>.
  (bytes: !$A.borrow(byte, l, n), limit: int limit, i: int i, wanted: int)
  : [j:nat | i <= j; j <= limit] int j =
  if i >= limit then i
  else if byte2int0($A.read<byte>(bytes, i)) = wanted then _run_of(bytes, limit, i + 1, wanted)
  else i

(* The start of the line, at or after start, that closes a fence of width bytes of c: at least
   width of them and then only blanks; the limit when no line does *)
fun _closing {l:agz}{n:pos}{limit:nat | limit <= n}{start:nat | start <= limit} .<limit - start>.
  (bytes: !$A.borrow(byte, l, n), limit: int limit, start: int start, c: int, width: int)
  : [j:nat | start <= j; j <= limit] int j =
  if start >= limit then limit
  else let
    val raw = find_byte(bytes, limit, start, 10)
    val stop = _trim_cr(bytes, start, raw)
    val e = _run_of(bytes, stop, start, c)
    val closes = (if e - start >= width then _run(bytes, stop, e, 2) >= stop else false): bool
  in
    if closes then start
    else if raw >= limit then limit
    else _closing(bytes, limit, raw + 1, c, width)
  end

(* Whether bytes[a, e), with \| read as |, are bytes[c, ce) *)
fun _unescaped_is {l:agz}{n:pos}{e:nat | e <= n}{a:nat | a <= e}{ce:nat | ce <= n}
  {c:nat | c <= ce} .<e - a>.
  (bytes: !$A.borrow(byte, l, n), a: int a, e: int e, c: int c, ce: int ce): bool =
  if a >= e then c >= ce
  else if c >= ce then false
  else let
    val x = byte2int0($A.read<byte>(bytes, a))
    val y = byte2int0($A.read<byte>(bytes, c))
  in
    if a + 1 < e then
      (if x = 92 then
         (if byte2int0($A.read<byte>(bytes, a + 1)) = 124 then
            (if y = 124 then _unescaped_is(bytes, a + 2, e, c + 1, ce) else false)
          else if x = y then _unescaped_is(bytes, a + 1, e, c + 1, ce)
          else false)
       else if x = y then _unescaped_is(bytes, a + 1, e, c + 1, ce)
       else false)
    else if x = y then _unescaped_is(bytes, a + 1, e, c + 1, ce)
    else false
  end

(* The start of the next run of exactly width backticks at or after i, else stop *)
fun _span_end {l:agz}{n:pos}{stop:nat | stop <= n}{i:nat | i <= stop} .<stop - i>.
  (bytes: !$A.borrow(byte, l, n), stop: int stop, i: int i, width: int)
  : [j:nat | i <= j; j <= stop] int j =
  if i >= stop then stop
  else let
    val k = find_byte(bytes, stop, i, 96)
    val m = _run_of(bytes, stop, k, 96)
  in
    if k >= stop then stop
    else if m - k = width then k
    else if m > i then _span_end(bytes, stop, m, width)
    else stop
  end

(* The end of the table cell that starts at i: the next | that is not escaped as \|, else stop *)
fun _cell_end {l:agz}{n:pos}{stop:nat | stop <= n}{i:nat | i <= stop} .<stop - i>.
  (bytes: !$A.borrow(byte, l, n), stop: int stop, i: int i): [j:nat | i <= j; j <= stop] int j =
  if i >= stop then stop
  else let
    val x = byte2int0($A.read<byte>(bytes, i))
  in
    if x = 124 then i
    else if x <> 92 then _cell_end(bytes, stop, i + 1)
    else if i + 1 >= stop then stop
    else if byte2int0($A.read<byte>(bytes, i + 1)) = 124 then _cell_end(bytes, stop, i + 2)
    else _cell_end(bytes, stop, i + 1)
  end

(* The start of the cell k cells after the one that starts at i, else stop *)
fun _cell_from {l:agz}{n:pos}{stop:nat | stop <= n}{i:nat | i <= stop} .<stop - i>.
  (bytes: !$A.borrow(byte, l, n), stop: int stop, i: int i, k: int)
  : [j:nat | i <= j; j <= stop] int j =
  if k <= 0 then i
  else let
    val e = _cell_end(bytes, stop, i)
  in
    if e >= stop then stop else _cell_from(bytes, stop, e + 1, k - 1)
  end

(* The number of the cell, from k for the one that starts at i, whose text without the blanks at
   its ends is Command; -1 when none is *)
fun _command_cell {l:agz}{n:pos}{stop:nat | stop <= n}{i:nat | i <= stop} .<stop - i>.
  (bytes: !$A.borrow(byte, l, n), stop: int stop, i: int i, k: int): int = let
  val e = _cell_end(bytes, stop, i)
  val a = _run(bytes, e, i, 2)
  val b = _rstrip(bytes, a, e)
in
  if span_is(bytes, a, b, "Command") then k
  else if e >= stop then ~1
  else _command_cell(bytes, stop, e + 1, k + 1)
end

(* Whether the line bytes[start, stop) is a delimiter row of a table: only |, -, :, blanks, and a - *)
fun _delimiter_bytes {l:agz}{n:pos}{stop:nat | stop <= n}{i:nat | i <= stop} .<stop - i>.
  (bytes: !$A.borrow(byte, l, n), stop: int stop, i: int i, dash: bool): bool =
  if i >= stop then dash
  else let
    val x = byte2int0($A.read<byte>(bytes, i))
  in
    if x = 45 then _delimiter_bytes(bytes, stop, i + 1, true)
    else if x = 124 || x = 58 || x = 32 || x = 9 then _delimiter_bytes(bytes, stop, i + 1, dash)
    else false
  end

(* Whether the line bytes[start, stop) is a table row: blanks, then | *)
fn _table_line {l:agz}{n:pos}{stop:nat | stop <= n}{start:nat | start <= stop}
  (bytes: !$A.borrow(byte, l, n), stop: int stop, start: int start): bool =
  _is_at(bytes, stop, _run(bytes, stop, start, 2), 124)

(* The command cell of a table whose first line is bytes[start, stop) (command column): the number
   of its Command cell when it is a header (the line after its LF, so a CR LF body too, is a
   delimiter row) that names one, else -1 *)
fn _table_command_cell {l:agz}{n:pos}{limit:nat | limit <= n}{stop:nat | stop <= limit}
  {start:nat | start <= stop}
  (bytes: !$A.borrow(byte, l, n), limit: int limit, start: int start, stop: int stop): int = let
  val raw = find_byte(bytes, limit, start, 10)
in
  if raw >= limit then ~1
  else let
    val next = raw + 1
    val next_raw = find_byte(bytes, limit, next, 10)
    val next_stop = _trim_cr(bytes, next, next_raw)
    val a = _run(bytes, stop, start, 2)
  in
    if ~_table_line(bytes, next_stop, next) then ~1
    else if ~_delimiter_bytes(bytes, next_stop, next, false) then ~1
    else if a >= stop then ~1
    else _command_cell(bytes, stop, a + 1, 0)
  end
end

(* Whether the first code span of bytes[a, stop), \| read as |, is bytes[c, ce) (one space at each
   end of the span is taken off, as CommonMark does) *)
fn _span_is_command {l:agz}{n:pos}{stop:nat | stop <= n}{a:nat | a <= stop}{ce:nat | ce <= n}
  {c:nat | c <= ce}
  (bytes: !$A.borrow(byte, l, n), stop: int stop, a: int a, c: int c, ce: int ce): bool = let
  val k = find_byte(bytes, stop, a, 96)
  val m = _run_of(bytes, stop, k, 96)
in
  if m <= k then false
  else let
    val q = _span_end(bytes, stop, m, m - k)
  in
    if q >= stop then false
    else if q - m < 2 then _unescaped_is(bytes, m, q, c, ce)
    else if ~_is_at(bytes, stop, m, 32) then _unescaped_is(bytes, m, q, c, ce)
    else if ~_is_at(bytes, stop, q - 1, 32) then _unescaped_is(bytes, m, q, c, ce)
    else if _run_of(bytes, q, m, 32) >= q then _unescaped_is(bytes, m, q, c, ce)
    else _unescaped_is(bytes, m + 1, q - 1, c, ce)
  end
end

(* Whether the line bytes[start, stop) is a table row whose command is bytes[c, ce): the code span
   of its cell number column when column is 0 or more (the table's header names a Command cell,
   keyword: text-lint command column, #1201), else the first code span of the row (a table with no
   Command cell, as text-lint's own fixtures have: | # | Row | Expected |) *)
fn _row_is {l:agz}{n:pos}{stop:nat | stop <= n}{start:nat | start <= stop}{ce:nat | ce <= n}
  {c:nat | c <= ce}
  (bytes: !$A.borrow(byte, l, n), stop: int stop, start: int start, column: int, c: int c,
   ce: int ce): bool = let
  val a = _run(bytes, stop, start, 2)
in
  if ~_is_at(bytes, stop, a, 124) then false
  else if column < 0 then _span_is_command(bytes, stop, a, c, ce)
  else if a >= stop then false
  else let
    val cell = _cell_from(bytes, stop, a + 1, column)
    val cell_stop = _cell_end(bytes, stop, cell)
  in _span_is_command(bytes, cell_stop, cell, c, ce) end
end

(* Whether the line bytes[start, stop) is "## " and the name at a word edge *)
fn _section_is {l:agz}{n:pos}{stop:nat | stop <= n}{start:nat | start <= stop}{name_len:nat}
  (bytes: !$A.borrow(byte, l, n), stop: int stop, start: int start, name: string name_len)
  : bool =
  if start + 3 > stop then false
  else if ~_starts(bytes, stop, start, "## ", false) then false
  else if ~_starts(bytes, stop, start + 3, name, false) then false
  else ~_kind_at(bytes, stop, start + 3 + g1u2i(string1_length(name)), 4)

(* Whether bytes[c, ce) is the command of a row of the Plan or the Execution, in the lines from
   start (rows says whether start is in one of those sections; column is the command cell of the
   table the line before start is in, -2 when it is in none) *)
fun _row_command {l:agz}{n:pos}{limit:nat | limit <= n}{start:nat | start <= limit}
  {ce:nat | ce <= n}{c:nat | c <= ce} .<limit - start>.
  (bytes: !$A.borrow(byte, l, n), limit: int limit, start: int start, rows: bool, column: int,
   c: int c, ce: int ce): bool = let
  val raw = find_byte(bytes, limit, start, 10)
  val stop = _trim_cr(bytes, start, raw)
  val here_rows =
    (if _section_is(bytes, stop, start, "Plan") then true
     else if _section_is(bytes, stop, start, "Execution") then true
     else if _starts(bytes, stop, start, "## ", false) then false
     else rows): bool
  val table = _table_line(bytes, stop, start)
  val here_column =
    (if ~table then ~2
     else if column > ~2 then column
     else _table_command_cell(bytes, limit, start, stop)): int
  val found = (if here_rows then _row_is(bytes, stop, start, here_column, c, ce) else false): bool
in
  if found then true
  else if raw >= limit then false
  else _row_command(bytes, limit, raw + 1, here_rows, here_column, c, ce)
end

(* White space as Python's str.isspace has it, in ASCII: tab to CR, 28 to 31, space *)
fn _white (c: int): bool = c = 32 || (c >= 9 && c <= 13) || (c >= 28 && c <= 31)

(* The length of the white space character that ends at e, in UTF-8, after a: 1 for ASCII's, 2 for
   U+0085 and U+00A0, 3 for U+1680, U+2000 to U+200A, U+2028, U+2029, U+202F, U+205F and U+3000 (the
   code points above ASCII that Python's str.isspace, and so str.rstrip in pitboss's text_digest,
   takes), 0 when it is none *)
fn _white_end {l:agz}{n:pos}{a:nat}{e:nat | a <= e; e <= n}
  (bytes: !$A.borrow(byte, l, n), a: int a, e: int e): [k:nat | k <= e - a] int k =
  if e - a < 1 then 0
  else let
    val z = byte2int0($A.read<byte>(bytes, e - 1))
  in
    if _white(z) then 1
    else if e - a < 2 then 0
    else let
      val y = byte2int0($A.read<byte>(bytes, e - 2))
    in
      if y = 194 && (z = 133 || z = 160) then 2
      else if e - a < 3 then 0
      else let
        val x = byte2int0($A.read<byte>(bytes, e - 3))
        val three =
          (x = 225 && y = 154 && z = 128)
          || (x = 226 && y = 128 && ((z >= 128 && z <= 138) || z = 168 || z = 169 || z = 175))
          || (x = 226 && y = 129 && z = 159)
          || (x = 227 && y = 128 && z = 128)
      in if three then 3 else 0 end
    end
  end

fun _rstrip_white {l:agz}{n:pos}{a:nat}{e:nat | a <= e; e <= n} .<e - a>.
  (bytes: !$A.borrow(byte, l, n), a: int a, e: int e): [x:nat | a <= x; x <= e] int x = let
  val k = _white_end(bytes, a, e)
in
  if k > 0 then _rstrip_white(bytes, a, e - k) else e
end

(* bytes[i, stop) appended to out with CR LF and CR as LF *)
fun _as_lf {l:agz}{n:pos}{stop:nat | stop <= n}{i:nat | i <= stop}
  {used:nat | used + (stop - i) <= 524288} .<stop - i>.
  (bytes: !$A.borrow(byte, l, n), i: int i, stop: int stop,
   out: !$B.builder(used) >> [m:nat | m <= used + (stop - i)] $B.builder(m)): void =
  if i >= stop then ()
  else if byte2int0($A.read<byte>(bytes, i)) <> 13 then let
    val () = put_range(bytes, i, i + 1, out)
  in _as_lf(bytes, i + 1, stop, out) end
  else if i + 1 >= stop then $B.put_char(out, 10)
  else if byte2int0($A.read<byte>(bytes, i + 1)) = 10 then _as_lf(bytes, i + 1, stop, out)
  else let
    val () = $B.put_char(out, 10)
  in _as_lf(bytes, i + 1, stop, out) end

(* Whether the text digest of bytes[inside, close) (text_digest of pitboss) is bytes[d, d + 16) *)
fn _digest_is {l:agz}{n:pos}{close:nat | close <= n; close <= 524288}{inside:nat | inside <= close}
  {d:nat | d + 16 <= n}
  (bytes: !$A.borrow(byte, l, n), inside: int inside, close: int close, d: int d): bool = let
  val e = _rstrip_white(bytes, inside, close)
  var text : $B.builder(0) = $B.create()
  val () = _as_lf(bytes, inside, e, text)
  val @(array, used) = $B.to_arr(text)
  val state = $S.init()
  val () = $S.update(state, array, used)
  val () = $A.free<byte>(array)
  val digest = $A.alloc<byte>(64)
  val () = $S.finish(state, digest)
  val @(frozen, view) = $A.freeze<byte>(digest)
  val same = spans_equal(view, 0, 16, bytes, d, d + 16)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in same end

(* What is wrong with the fenced block whose opening line is bytes[start, stop), whose contents
   are bytes[inside, close) and whose closing line starts at close (the limit when it has none):
   0 nothing (pitboss expand wrote it), 1 its fence does not name a digest, 2 its closing fence
   is not its opening one, 3 it does not start with "$ ", 4 its digest is not its contents', 5 its
   command is no row's *)
fn _block_fault {l:agz}{n:pos}{limit:nat | limit <= n; limit <= 524288}{stop:nat | stop <= limit}
  {start:nat | start <= stop}{inside:nat | inside <= limit}{close:nat | inside <= close; close <= limit}
  (bytes: !$A.borrow(byte, l, n), limit: int limit, start: int start, stop: int stop,
   inside: int inside, close: int close): int = let
  val f = _run_of(bytes, stop, start, 96)
in
  if f - start < 3 then 1
  else if f + 22 > stop then 1
  else if ~_starts(bytes, stop, f, "pitboss-expand sha256=", false) then 1
  else let
    val d = f + 22
    val de = _run(bytes, stop, d, 3)
    val head_end = (if de + 6 > stop then de
      else if ~_starts(bytes, stop, de, " head=", false) then de
      else _run(bytes, stop, de + 6, 3)): [x:nat | x <= stop] int x
    val after = (if head_end - de = 46 then head_end else de): [x:nat | x <= stop] int x
  in
    if de - d <> 16 then 1
    else if _run(bytes, stop, after, 2) < stop then 1
    else if close >= limit then 2
    else if _run_of(bytes, limit, close, 96) - close <> f - start then 2
    else if inside + 2 > close then 3
    else if ~_starts(bytes, close, inside, "$ ", false) then 3
    else if ~_digest_is(bytes, inside, close, d) then 4
    else let
      val command_raw = find_byte(bytes, close, inside + 2, 10)
      val command_stop = _trim_cr(bytes, inside + 2, command_raw)
    in
      if _row_command(bytes, limit, 0, false, ~2, inside + 2, command_stop) then 0 else 5
    end
  end
end

fn _expand_finding (out: !$B.sized_rope, line: int, fault: int, in_evidence: bool): void = let
  val () = $B.sized_rope_bput(out, "PR body:")
  val () = put_number(out, line)
  val () =
    if in_evidence then $B.sized_rope_bput(out, ": Evidence block not produced by `pitboss expand <template>`: ")
    else $B.sized_rope_bput(out, ": a $ block not produced by `pitboss expand <template>`: ")
  val () =
    if fault = 1 then $B.sized_rope_bput(out, "its fence does not open with pitboss-expand sha256=<16 hex digits>")
    else if fault = 2 then $B.sized_rope_bput(out, "it does not end with a fence of the backticks it opens with")
    else if fault = 3 then $B.sized_rope_bput(out, "its first line is not $ <command>")
    else if fault = 4 then $B.sized_rope_bput(out, "its contents do not have the sha256 its fence names")
    else $B.sized_rope_bput(out, "its $ line is not the command of a row of the Plan or the Execution")
in $B.sized_rope_bput(out, " (expand)\n") end

(* The finding of an Evidence section that ends with no fenced block (heading is the line of its
   heading): 1 when evidence and no block, else 0 *)
fn _empty_evidence (out: !$B.sized_rope, evidence: bool, heading: int, blocks: int): int =
  if ~evidence then 0
  else if blocks > 0 then 0
  else let
    val () = $B.sized_rope_bput(out, "PR body:")
    val () = put_number(out, heading)
    val () = $B.sized_rope_bput(out, ": the Evidence has no block produced by `pitboss expand <template>` (expand)\n")
  in 1 end

(* Whether a block outside the Evidence is judged: its fault is one, and it is a block of a command
   (it starts with "$ ") or its fence names pitboss-expand (every fault but the first) *)
fn _judged_outside (fault: int, dollar: bool): bool =
  if fault <= 0 then false else if fault = 1 then dollar else true

(* expand: the findings of the lines from start (line is its number; evidence whether it is in the
   Evidence section, heading the line of that section's heading and blocks how many fenced blocks
   it has had so far): one for each fenced block of the Evidence that pitboss expand did not write,
   one for each Evidence section that ends with no fenced block, and one for each block elsewhere
   that starts with "$ " or names pitboss-expand and is not one pitboss expand wrote: found and
   how many more. A tail call for each line, so the stack does not grow with the body (keyword:
   text-lint tail calls, #1219) *)
fun _expand_findings {l:agz}{n:pos}{limit:nat | limit <= n; limit <= 524288}
  {start:nat | start <= limit} .<limit - start>.
  (bytes: !$A.borrow(byte, l, n), limit: int limit, start: int start, line: int,
   evidence: bool, heading: int, blocks: int, out: !$B.sized_rope, found: int): int =
  if start >= limit then found + _empty_evidence(out, evidence, heading, blocks)
  else let
    val raw = find_byte(bytes, limit, start, 10)
    val stop = _trim_cr(bytes, start, raw)
    val ticks = _run_of(bytes, stop, start, 96) - start
    val tildes = _run_of(bytes, stop, start, 126) - start
    val c = (if ticks >= 3 then 96 else 126): int
    val width = (if ticks >= 3 then ticks else if tildes >= 3 then tildes else 0): int
  in
    if width <= 0 then let
      val is_heading = _is_heading(bytes, stop, start)
      val opens = (if evidence then false else is_heading): bool
      val closes = (if is_heading then false else _starts(bytes, stop, start, "## ", false)): bool
      val ended = (if closes then _empty_evidence(out, evidence, heading, blocks) else 0): int
      val here_evidence = (if opens then true else if closes then false else evidence): bool
      val here_heading = (if opens then line else heading): int
      val here_blocks = (if opens then 0 else blocks): int
    in
      if raw >= limit then found + ended + _empty_evidence(out, here_evidence, here_heading, here_blocks)
      else _expand_findings(bytes, limit, raw + 1, line + 1, here_evidence, here_heading,
        here_blocks, out, found + ended)
    end
    else if raw >= limit then let
      val fault = _block_fault(bytes, limit, start, stop, limit, limit)
      val judged = (if evidence then fault > 0 else _judged_outside(fault, false)): bool
      val () = if judged then _expand_finding(out, line, fault, evidence) else ()
    in if judged then found + 1 else found end
    else let
      val close = _closing(bytes, limit, raw + 1, c, width)
      val fault = _block_fault(bytes, limit, start, stop, raw + 1, close)
      val dollar = (if raw + 3 <= close then _starts(bytes, close, raw + 1, "$ ", false) else false): bool
      val judged = (if evidence then fault > 0 else _judged_outside(fault, dollar)): bool
      val () = if judged then _expand_finding(out, line, fault, evidence) else ()
      val here = (if judged then 1 else 0): int
      val close_raw = find_byte(bytes, limit, close, 10)
    in
      if close_raw >= limit then found + here
      else _expand_findings(bytes, limit, close_raw + 1,
        line + _count_lf(bytes, close_raw + 1, start, 0), evidence, heading, blocks + 1, out, found + here)
    end
  end

fn _malformed (out: !$B.sized_rope, line: int): int = let
  val () = $B.sized_rope_bput(out, "PR body: line ")
  val () = put_number(out, line)
  val () = $B.sized_rope_bput(out, " of tools/text-lint/phrases.txt is not a label, a pattern, an example and a reason separated by tabs (phrases)\n")
in 1 end

(* phrases: the findings of the phrases file lines from start (line is the number of that line,
   counted from the first). A line is blank, a comment (it starts with "#"), or fields separated by tabs:
   a label, a pattern (pattern.bats), an example the pattern matches, and what to do instead.
   A pattern found in the body is a finding that names the body's line, the label and the line of
   the file, and says what to do instead; a line of another form is a finding of its own. *)
fun _phrases {bl,pl:agz}{bn,pn:pos}{blimit:nat | blimit <= bn}{plimit:nat | plimit <= pn}
  {start:nat | start <= plimit} .<plimit - start>.
  (body: !$A.borrow(byte, bl, bn), blimit: int blimit,
   phrases: !$A.borrow(byte, pl, pn), plimit: int plimit, start: int start, line: int,
   out: !$B.sized_rope): int = let
  val raw = find_byte(phrases, plimit, start, 10)
  val stop = _trim_cr(phrases, start, raw)
  val e = _rstrip(phrases, start, stop)
  val here =
    (if e <= start then 0
     else if byte2int0($A.read<byte>(phrases, start)) = 35 then 0
     else let
       val t1 = find_byte(phrases, e, start, 9)
     in
       if t1 >= e then _malformed(out, line)
       else let
         val t2 = find_byte(phrases, e, t1 + 1, 9)
       in
         if t2 >= e then _malformed(out, line)
         else let
           val t3 = find_byte(phrases, e, t2 + 1, 9)
         in
           if t3 >= e then _malformed(out, line)
           else let
             val found = pattern_search(phrases, t2, t1 + 1, body, 0, blimit)
           in
             if found < 0 then 0
             else let
               val () = $B.sized_rope_bput(out, "PR body:")
               val () = put_number(out, 1 + _count_lf(body, found, 0, 0))
               val () = $B.sized_rope_bput(out, ": ")
               val () = $B.sized_rope_copy(out, phrases, start, t1)
               val () = $B.sized_rope_bput(out, ": a refused phrase (tools/text-lint/phrases.txt line ")
               val () = put_number(out, line)
               val () = $B.sized_rope_bput(out, "): ")
               val () = $B.sized_rope_copy(out, phrases, t3 + 1, e)
               val () = $B.sized_rope_bput(out, "\n")
             in 1 end
           end
         end
       end
     end): int
in
  if raw >= plimit then here
  else here + _phrases(body, blimit, phrases, plimit, raw + 1, line + 1, out)
end

(* The session URL the harness appends (bats-lang/repository-prototype#559, keyword: session URL
   ignored). The checks read a scrubbed copy of the body, made here and nowhere else: the same
   length, so the line numbers of the findings are the body's, with
     - a line that is only a https://claude.ai/code/session_... URL (blanks around it allowed)
       made blank, and
     - the "/session_..." of a "[Claude Code](https://claude.ai/code/session_...)" link taken out
       of the line, its length given back as blanks at the end of the line,
   so the body with and without the URL gets the same findings from every check. *)
fun _spaces {used:nat}{count:nat | used + count <= 524288} .<count>.
  (count: int count, out: !$B.builder(used) >> $B.builder(used + count)): void =
  if count <= 0 then ()
  else let
    val () = $B.put_char(out, 32)
  in _spaces(count - 1, out) end

(* The first place at or after i of bytes[0, limit) where the literal starts, or limit *)
fun _find_lit {l:agz}{n:pos}{limit:nat | limit <= n}{i:nat | i <= limit}{lit_len:nat} .<limit - i>.
  (bytes: !$A.borrow(byte, l, n), limit: int limit, i: int i, literal: string lit_len)
  : [j:nat | i <= j; j <= limit] int j =
  if i >= limit then i
  else if _starts(bytes, limit, i, literal, false) then i
  else _find_lit(bytes, limit, i + 1, literal)

(* Whether bytes[start, stop) is a session URL alone on its line (blanks around it allowed) *)
fn _session_only {l:agz}{n:pos}{stop:nat | stop <= n}{start:nat | start <= stop}
  (bytes: !$A.borrow(byte, l, n), stop: int stop, start: int start): bool = let
  val a = _run(bytes, stop, start, 2)
in
  if a + 31 > stop then false
  else if ~_starts(bytes, stop, a, "https://claude.ai/code/session_", false) then false
  else let
    val m = _run(bytes, stop, a + 31, 0)
  in _run(bytes, stop, m, 2) >= stop end
end

(* The line bytes[start, raw) (its end without the CR is stop) scrubbed and appended to out *)
fn _scrub_line {l:agz}{n:pos}{raw:nat | raw <= n; raw <= 524288}{stop:nat | stop <= raw}
  {start:nat | start <= stop}
  (bytes: !$A.borrow(byte, l, n), start: int start, stop: int stop, raw: int raw,
   out: !$B.builder(start) >> $B.builder(raw)): void =
  if _session_only(bytes, stop, start) then _spaces(raw - start, out)
  else let
    val link = _find_lit(bytes, stop, start, "[Claude Code](https://claude.ai/code/session_")
  in
    if link + 45 > stop then put_range(bytes, start, raw, out)
    else let
      val cut = link + 36
      val q = _run(bytes, stop, link + 45, 0)
      val () = put_range(bytes, start, cut, out)
      val () = put_range(bytes, q, raw, out)
    in _spaces(q - cut, out) end
  end

(* bytes[start, limit) scrubbed and appended to out, which holds start bytes: it holds limit after *)
fun _scrub {l:agz}{n:pos}{limit:nat | limit <= n; limit <= 524288}{start:nat | start <= limit}
  .<limit - start>.
  (bytes: !$A.borrow(byte, l, n), limit: int limit, start: int start,
   out: !$B.builder(start) >> $B.builder(limit)): void = let
  val raw = find_byte(bytes, limit, start, 10)
  val stop = _trim_cr(bytes, start, raw)
  val () = _scrub_line(bytes, start, stop, raw, out)
in
  if raw >= limit then ()
  else let
    val () = $B.put_char(out, 10)
  in _scrub(bytes, limit, raw + 1, out) end
end

(* The findings of the body body[0, len) for the head head[0, head_len) (an empty head is not
   compared) and the phrases phrases[0, phrases_len), one line each appended to out: how
   many (the phrases alone are phrase_findings), of the body as _scrub made it *)
fn _lint_clean {bl,rl,hl,pl:agz}{bn,rn,hn,pn:pos}{len:nat | len <= bn}{raw_len:nat | raw_len <= rn; raw_len <= 524288}
  {head_len:nat | head_len <= hn}{phrases_len:nat | phrases_len <= pn}
  (body: !$A.borrow(byte, bl, bn), len: int len, raw: !$A.borrow(byte, rl, rn), raw_len: int raw_len,
   head: !$A.borrow(byte, hl, hn), head_len: int head_len, phrases: !$A.borrow(byte, pl, pn),
   phrases_len: int phrases_len, out: !$B.sized_rope): int = let
  val first_ok = _first_line_fixes(body, len)
  val () = if first_ok then () else
    $B.sized_rope_bput(out, "PR body: the first line is Fixes #N for the ticket, and the pull request meets the Done-when as written (first-line)\n")
  val tickets_differ = _differs(body, len, 0, 0, 0)
  val () = if tickets_differ then
    $B.sized_rope_bput(out, "PR body: Fixes names more than one ticket; one ticket, one PR, and a dependency is its own ticket and PR (one-ticket)\n") else ()
  val head_at = _head_line(body, len, 0, ~1)
  val head_wrong = (if head_at < 0 then false
    else if head_len <= 0 then false
    else if head_len = 40 then ~spans_equal(body, head_at, head_at + 40, head, 0, head_len)
    else true): bool
  val head_missing = (head_at < 0): bool
  val () = if head_missing then
    $B.sized_rope_bput(out, "PR body: no line Head: <the commit SHA>; the body names the head it describes (head)\n") else ()
  val () = if head_at < 0 then () else if head_wrong then let
      val () = $B.sized_rope_bput(out, "PR body: it describes head ")
      val () = $B.sized_rope_copy(out, body, head_at, head_at + 40)
      val () = $B.sized_rope_bput(out, " but the head is ")
      val () = $B.sized_rope_copy(out, head, 0, head_len)
      val () = $B.sized_rope_bput(out, "; rewrite the body for the head (head)\n")
    in () end else ()
  val evidence = _evidence(body, len, 0, false, false, false)
  val () = if evidence = 0 || evidence = 2 then
    $B.sized_rope_bput(out, "PR body: no Evidence heading; every claim has its command and raw output (evidence)\n")
    else if evidence = 1 then
    $B.sized_rope_bput(out, "PR body: no fenced block that starts with $ <command> and holds its raw output (evidence)\n")
    else ()
  val expand_count = _expand_findings(raw, raw_len, 0, 1, false, 0, 0, out, 0)
  val phrase_count = _phrases(body, len, phrases, phrases_len, 0, 1, out)
in
  let
    val a = (if first_ok then 0 else 1): int
    val b = (if tickets_differ then 1 else 0): int
    val c = (if head_missing then 1 else 0): int
    val d = (if head_wrong then 1 else 0): int
    val e = (if evidence = 3 then 0 else 1): int
  in a + b + c + d + e + expand_count + phrase_count end
end

(* The findings of the body body[0, len): the checks of _lint_clean on the scrubbed copy of it *)
#pub fn lint_body {bl,hl,pl:agz}{bn,hn,pn:pos}{len:nat | len <= bn; len <= 524288}{head_len:nat | head_len <= hn}
  {phrases_len:nat | phrases_len <= pn}
  (body: !$A.borrow(byte, bl, bn), len: int len, head: !$A.borrow(byte, hl, hn),
   head_len: int head_len, phrases: !$A.borrow(byte, pl, pn), phrases_len: int phrases_len,
   out: !$B.sized_rope): int

implement lint_body (body, len, head, head_len, phrases, phrases_len, out) = let
  var clean : $B.builder(0) = $B.create()
  val () = _scrub(body, len, 0, clean)
  val @(array, used) = $B.to_arr(clean)
  val @(frozen, view) = $A.freeze<byte>(array)
  val count = _lint_clean(view, used, body, len, head, head_len, phrases, phrases_len, out)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in count end

(* Whether the pull request is exempt: the branch ref[0, ref_len) starts with relock/ or publish/
   (a pull request made by a workflow of ours, which closes no ticket: publish.yml opens publish/<archive>,
   bats-lang/repository-prototype#703) or the login login[0, login_len) ends with [bot] *)
#pub fn is_exempt {rl,ll:agz}{rn,ln:pos}{ref_len:nat | ref_len <= rn}{login_len:nat | login_len <= ln}
  (ref: !$A.borrow(byte, rl, rn), ref_len: int ref_len,
   login: !$A.borrow(byte, ll, ln), login_len: int login_len): bool

implement is_exempt (ref, ref_len, login, login_len) =
  if _starts(ref, ref_len, 0, "relock/", false) then true
  else if _starts(ref, ref_len, 0, "publish/", false) then true
  else if login_len >= 5 then span_is(login, login_len - 5, login_len, "[bot]")
  else false

(* The findings of the phrases alone, as lint_body gives them *)
#pub fn phrase_findings {bl,pl:agz}{bn,pn:pos}{len:nat | len <= bn; len <= 524288}{phrases_len:nat | phrases_len <= pn}
  (body: !$A.borrow(byte, bl, bn), len: int len, phrases: !$A.borrow(byte, pl, pn),
   phrases_len: int phrases_len, out: !$B.sized_rope): int

implement phrase_findings (body, len, phrases, phrases_len, out) = let
  var clean : $B.builder(0) = $B.create()
  val () = _scrub(body, len, 0, clean)
  val @(array, used) = $B.to_arr(clean)
  val @(frozen, view) = $A.freeze<byte>(array)
  val count = _phrases(view, used, phrases, phrases_len, 0, 1, out)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in count end
