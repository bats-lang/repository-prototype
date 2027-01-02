(* audit -- every workflow file and every file under .github/ISSUE_TEMPLATE of every
   non-archived repository of the organisation is allowlisted by its hash or equals a
   template (bats-lang/repository-prototype#396, #406). Keyword: pin-audit.

   A file under .github/ISSUE_TEMPLATE is judged the same way against the templates of
   tools/pin-audit/templates/ISSUE_TEMPLATE (files ending in .md, no holes, so equal byte for byte).

   A workflow file passes when exactly one holds, and is "not canonical"
   otherwise: its sha256, taken with the commit and the comment of each pinned
   `uses:` line blanked (pins.bats, keyword: pin-audit blanked pins), is listed with
   its repository and path in tools/pin-audit/allowlist.txt (allowlist.bats), or its bytes are a
   template of tools/pin-audit/templates with the holes filled
   (template.bats). No line rule, no per-job rule, no YAML.

   Bounds: a text is at most 524288 bytes (a file over it is a failure of
   its own, said and counted, never cut), a repository name and a path at
   most 255 bytes. *)

#include "share/atspre_staload.hats"

#use array as A
#use builder as B
#use env as E
#use file as F
#use list as L
#use process as P
#use result as R

staload "support.sats"
staload "allowlist.sats"
staload "pins.sats"
staload "template.sats"
staload "ticket.sats"
staload "skiplist.sats"

(* ============================================================
   Constant paths
   ============================================================ *)

(* ============================================================
   The templates: every *.yml of tools/pin-audit/templates
   ============================================================ *)

(* What one template was: it could not be read whole, it was read and the
   file is not it, it was read and the file is it. Every caller matches all
   three (case+). *)
datatype template_result =
  | Template_unreadable
  | Template_other
  | Template_equal

(* The path of the directory of the templates of the workflow files, or of the issue-template files
   (.github/ISSUE_TEMPLATE, bats-lang/repository-prototype#406) *)
fn _directory_path (issue: bool): path_text =
  if issue then let
    var directory : $B.builder(0) = $B.create()
    val () = $B.bput(directory, "tools/pin-audit/templates/ISSUE_TEMPLATE")
    val @(directory_array, directory_len) = $B.to_arr(directory)
  in @(directory_array, directory_len) end
  else let
    var directory : $B.builder(0) = $B.create()
    val () = $B.bput(directory, "tools/pin-audit/templates")
    val @(directory_array, directory_len) = $B.to_arr(directory)
  in @(directory_array, directory_len) end

(* The path of the template whose file name is name_view[0, name_len), in that directory *)
fn _template_path {name_loc:agz}{name_len:nat | name_len <= 255}
  (name_view: !$A.borrow(byte, name_loc, 1024), name_len: int name_len, issue: bool): path_text =
  if issue then let
    var path : $B.builder(0) = $B.create()
    val () = $B.bput(path, "tools/pin-audit/templates/ISSUE_TEMPLATE/")
    val () = put_range(name_view, 0, name_len, path)
    val @(path_array, path_len) = $B.to_arr(path)
  in @(path_array, path_len) end
  else let
    var path : $B.builder(0) = $B.create()
    val () = $B.bput(path, "tools/pin-audit/templates/")
    val () = put_range(name_view, 0, name_len, path)
    val @(path_array, path_len) = $B.to_arr(path)
  in @(path_array, path_len) end

(* The template whose file name is template_name_view[0, template_name_len) (at most 255 bytes) against
   the file file_text[0, file_len); with report it says what it found *)
fn _try_template {template_name_loc,file_loc:agz}{template_name_len:nat | template_name_len <= 255}{file_len:nat | file_len <= 524288}
  (template_name_view: !$A.borrow(byte, template_name_loc, 1024), template_name_len: int template_name_len,
   file_text: !$A.borrow(byte, file_loc, 524288), file_len: int file_len, issue: bool, report: bool): template_result = let
  val @(path_array, path_len) = _template_path(template_name_view, template_name_len, issue)
  val @(path_frozen, path_view) = $A.freeze<byte>(path_array)
  var content : $B.builder(0) = $B.create()
  val @(ended, why) = read_file(path_view, path_len, content)
  val () = $A.drop<byte>(path_frozen, path_view)
  val () = $A.free<byte>($A.thaw<byte>(path_frozen))
  val @(content_array, content_len) = $B.to_arr(content)
  val @(content_frozen, content_view) = $A.freeze<byte>(content_array)
  val result =
    (case+ ended of
     | Read_whole() => let
         val () =
           if report then let
             val () = print! ("   template ")
             val () = print_range(template_name_view, 0, template_name_len)
           in println! (": read, ", content_len, " bytes") end
           else ()
       in
         if template_matches(content_view, content_len, file_text, file_len) then Template_equal() else Template_other()
       end
     | Read_too_long() => let
         val () = print! ("::error title=pin audit::template ")
         val () = print_range(template_name_view, 0, template_name_len)
       in (println! (" is longer than the 524288 bytes the audit reads"); Template_unreadable()) end
     | Read_failed() => let
         val () = print! ("::error title=pin audit::template ")
         val () = print_range(template_name_view, 0, template_name_len)
       in (println! (" could not be read: ", why); Template_unreadable()) end): template_result
  val () = $A.drop<byte>(content_frozen, content_view)
  val () = $A.free<byte>($A.thaw<byte>(content_frozen))
in result end

(* Entry i and after of the templates directory: the length of the name of
   the first template the file file_text[0, file_len) is (copied to name_out), else 0,
   with how many templates were read and how many could not be. With
   report, no template is looked for: every one is read and said. *)
fun _scan {n:nat}{i:nat | i <= n}{file_loc,out_loc:agz}{file_len:nat | file_len <= 524288} .<n - i>.
  (entries: !$F.entries(n), n: int n, i: int i,
   file_text: !$A.borrow(byte, file_loc, 524288), file_len: int file_len,
   name_out: !$A.arr(byte, out_loc, 256), issue: bool, report: bool, loaded: int, bad: int)
  : @([found_len:nat | found_len <= 255] int found_len, int, int) =
  if i >= n then @(0, loaded, bad)
  else let
    val name_buffer = $A.alloc<byte>(1024)
    val name_len = $F.entries_name(entries, i, name_buffer, 1024)
    val @(name_frozen, name_view) = $A.freeze<byte>(name_buffer)
    val yml =
      (if issue then (if name_len >= 4 then lit_step(name_view, name_len, name_len - 3, ".md") >= 0 else false)
       else if name_len >= 5 then lit_step(name_view, name_len, name_len - 4, ".yml") >= 0 else false): bool
    val @(found, loaded2, bad2) =
      (if ~yml then @(0, loaded, bad)
       else if name_len > 255 then let
         val () = print! ("::error title=pin audit::a template name of ", name_len, " bytes is longer than the 255 the audit will put in a path")
         val () = println! ()
       in @(0, loaded, bad + 1) end
       else
         (case+ _try_template(name_view, name_len, file_text, file_len, issue, report) of
          | Template_unreadable() => @(0, loaded, bad + 1)
          | Template_other() => @(0, loaded + 1, bad)
          | Template_equal() =>
              if report then @(0, loaded + 1, bad)
              else let val () = copy_into(name_view, name_len, name_out) in @(name_len, loaded + 1, bad) end)): @([found_len:nat | found_len <= 255] int found_len, int, int)
    val () = $A.drop<byte>(name_frozen, name_view)
    val () = $A.free<byte>($A.thaw<byte>(name_frozen))
  in
    if found > 0 then @(found, loaded2, bad2)
    else _scan(entries, n, i + 1, file_text, file_len, name_out, issue, report, loaded2, bad2)
  end

(* The name of the template the file file_text[0, file_len) is, in name_out[0, result),
   or 0 when it is none *)
fn _template_of {file_loc,out_loc:agz}{file_len:nat | file_len <= 524288}
  (file_text: !$A.borrow(byte, file_loc, 524288), file_len: int file_len, issue: bool, name_out: !$A.arr(byte, out_loc, 256))
  : [found_len:nat | found_len <= 255] int found_len = let
  val @(path_array, path_len) = _directory_path(issue)
  val @(path_frozen, path_view) = $A.freeze<byte>(path_array)
  val listed = dir_entries(path_view, path_len)
  val () = $A.drop<byte>(path_frozen, path_view)
  val () = $A.free<byte>($A.thaw<byte>(path_frozen))
in
  case+ listed of
  | ~$R.err(_) => 0
  | ~$R.ok(entries) => let
      val @(found, _, _) = _scan(entries, $F.entries_count(entries), 0, file_text, file_len, name_out, issue, false, 0, 0)
      val () = $F.entries_free(entries)
    in found end
end

(* Reads every template of one directory once and says each: how many were read and how many
   could not be (a missing directory counts as one) *)
fn _templates_check_in (issue: bool): @(int, int) = let
  val @(path_array, path_len) = _directory_path(issue)
  val @(path_frozen, path_view) = $A.freeze<byte>(path_array)
  val listed = dir_entries(path_view, path_len)
  val () = $A.drop<byte>(path_frozen, path_view)
  val () = $A.free<byte>($A.thaw<byte>(path_frozen))
  val empty = $A.alloc<byte>(524288)
  val @(empty_frozen, empty_view) = $A.freeze<byte>(empty)
  val counts =
    (case+ listed of
     | ~$R.err(failure) => let
         val () = print! ("::error title=pin audit::the templates directory ")
         val () = if issue then print! ("tools/pin-audit/templates/ISSUE_TEMPLATE") else print! ("tools/pin-audit/templates")
       in (println! (" could not be read: ", $F.io_error_text(failure)); @(0, 1)) end
     | ~$R.ok(entries) => let
         val name_out = $A.alloc<byte>(256)
         val @(_, loaded, bad) = _scan(entries, $F.entries_count(entries), 0, empty_view, 0, name_out, issue, true, 0, 0)
         val () = $A.free<byte>(name_out)
         val () = $F.entries_free(entries)
       in @(loaded, bad) end): @(int, int)
  val () = $A.drop<byte>(empty_frozen, empty_view)
  val () = $A.free<byte>($A.thaw<byte>(empty_frozen))
in counts end

(* Reads every template, of the workflow files and of the issue-template files, once and says each *)
fn _templates_check (): @(int, int) = let
  val @(workflow_loaded, workflow_bad) = _templates_check_in(false)
  val @(issue_loaded, issue_bad) = _templates_check_in(true)
in @(workflow_loaded + issue_loaded, workflow_bad + issue_bad) end

(* ============================================================
   The counts
   ============================================================ *)

(* Workflow files, those passed by their hash, those passed by a template,
   those not canonical, those over the bound, those unreadable, and the
   failures of a repository itself (its name, its clone, its list of
   workflows) *)
typedef tally = @(int, int, int, int, int, int, int)

(* The column of the counts a file or a failure goes into: hashed, templated,
   not canonical, over the bound, unreadable; Column_repository is one more
   repository error and no file. Every caller matches all six (case+). *)
datatype column =
  | Column_hashed
  | Column_templated
  | Column_not_canonical
  | Column_over_bound
  | Column_unreadable
  | Column_repository

(* One more file in the column, or one more repository error *)
fn _bump (counts: tally, which: column): tally = let
  val @(files, hashed, templated, not_canonical, over_bound, unreadable, repository_errors) = counts
in
  case+ which of
  | Column_hashed() => @(files + 1, hashed + 1, templated, not_canonical, over_bound, unreadable, repository_errors)
  | Column_templated() => @(files + 1, hashed, templated + 1, not_canonical, over_bound, unreadable, repository_errors)
  | Column_not_canonical() => @(files + 1, hashed, templated, not_canonical + 1, over_bound, unreadable, repository_errors)
  | Column_over_bound() => @(files + 1, hashed, templated, not_canonical, over_bound + 1, unreadable, repository_errors)
  | Column_unreadable() => @(files + 1, hashed, templated, not_canonical, over_bound, unreadable + 1, repository_errors)
  | Column_repository() => @(files, hashed, templated, not_canonical, over_bound, unreadable, repository_errors + 1)
end

fn _failures (counts: tally): int = let
  val @(_, _, _, not_canonical, over_bound, unreadable, repository_errors) = counts
in not_canonical + over_bound + unreadable + repository_errors end

(* The files not canonical: one more line of offenders for a ticket,
   `<path><tab><sha256 or ->` and a newline (bats-lang/repository-prototype#405) *)
fn _offender {path_loc,hash_loc:agz}{path_start,path_end:nat | path_start <= path_end; path_end <= 524288}
  (offenders: !$B.sized_rope, path_text: !$A.borrow(byte, path_loc, 524288), path_start: int path_start, path_end: int path_end,
   hash_text: !$A.borrow(byte, hash_loc, 64), hashed: bool): void = let
  val () = $B.sized_rope_copy(offenders, path_text, path_start, path_end)
  val () = $B.sized_rope_put(offenders, 9)
  val () = if hashed then $B.sized_rope_copy(offenders, hash_text, 0, 64) else $B.sized_rope_put(offenders, 45)
in $B.sized_rope_put(offenders, 10) end

(* ============================================================
   One workflow file
   ============================================================ *)

(* The start of a file's failure line: the annotation, the repository, the
   path *)
fn _file_error {repository_loc,path_loc:agz}{repository_start,repository_end,path_start,path_end:nat | repository_start <= repository_end; repository_end <= 524288; path_start <= path_end; path_end <= 524288}
  (repository_text: !$A.borrow(byte, repository_loc, 524288), repository_start: int repository_start, repository_end: int repository_end,
   path_text: !$A.borrow(byte, path_loc, 524288), path_start: int path_start, path_end: int path_end): void = let
  val () = print! ("::error title=pin audit::")
  val () = print_range(repository_text, repository_start, repository_end)
  val () = print! (": ")
  val () = print_range(path_text, path_start, path_end)
in print! (": ") end

(* The start of a file's passing line *)
fn _file_pass {path_loc:agz}{path_start,path_end:nat | path_start <= path_end; path_end <= 524288}
  (path_text: !$A.borrow(byte, path_loc, 524288), path_start: int path_start, path_end: int path_end): void = let
  val () = print! ("   ")
  val () = print_range(path_text, path_start, path_end)
in print! (": pass, ") end

(* The file whose bytes are content_text[0, content_len) and whose sha256 with its pins blanked is hash_text[0, 64): its
   verdict is printed and its column returned *)
fn _verdict {repository_loc,path_loc,content_loc,hash_loc,allowlist_loc:agz}{repository_start,repository_end,path_start,path_end,content_len,allowlist_len:nat | repository_start <= repository_end; repository_end <= 524288; path_start <= path_end; path_end <= 524288; content_len <= 524288; allowlist_len <= 524288}
  (repository_text: !$A.borrow(byte, repository_loc, 524288), repository_start: int repository_start, repository_end: int repository_end,
   path_text: !$A.borrow(byte, path_loc, 524288), path_start: int path_start, path_end: int path_end,
   content_text: !$A.borrow(byte, content_loc, 524288), content_len: int content_len,
   hash_text: !$A.borrow(byte, hash_loc, 64),
   allowlist_text: !$A.borrow(byte, allowlist_loc, 524288), allowlist_len: int allowlist_len,
   hints: bool, offenders: !$B.sized_rope): column = let
  val @(slot, line_number) = allowlist_find(allowlist_text, allowlist_len, repository_text, repository_start, repository_end, path_text, path_start, path_end, hash_text)
  val issue = (lit_step(path_text, path_end, path_start, ".github/ISSUE_TEMPLATE/") >= 0): bool
  val name_out = $A.alloc<byte>(256)
  val named = _template_of(content_text, content_len, issue, name_out)
  val @(template_name_frozen, template_name_view) = $A.freeze<byte>(name_out)
  val listed = (case+ slot of | Hash_current() => true | Hash_next() => true | Hash_unlisted() => false): bool
  val verdict_column =
    (if listed && named = 0 then let
       val () = _file_pass(path_text, path_start, path_end)
       val () = print! ("its sha256 is the ")
       val () =
         (case+ slot of
          | Hash_current() => print! ("current")
          | Hash_next() => print! ("next")
          | Hash_unlisted() => print! ("unlisted"))
       val () = print! (" hash of tools/pin-audit/allowlist.txt line ", line_number)
     in (println! (); Column_hashed()) end
     else if ~listed && named > 0 then let
       val () = _file_pass(path_text, path_start, path_end)
       val () = print! ("equal to the template ")
       val () = print_range(template_name_view, 0, named)
     in (println! (" with its holes filled"); Column_templated()) end
     else if listed then let
       val () = _file_error(repository_text, repository_start, repository_end, path_text, path_start, path_end)
       val () = print! ("not canonical: its sha256 is listed in tools/pin-audit/allowlist.txt line ", line_number, " and it equals the template ")
       val () = print_range(template_name_view, 0, named)
       val () = _offender(offenders, path_text, path_start, path_end, hash_text, true)
     in (println! ("; exactly one may hold: drop the allowlist entry"); Column_not_canonical()) end
     else let
       val () = _file_error(repository_text, repository_start, repository_end, path_text, path_start, path_end)
       val () = print! ("not canonical: its sha256 ")
       val () = print_range(hash_text, 0, 64)
       val () = _offender(offenders, path_text, path_start, path_end, hash_text, true)
       val () = println! (" is not listed for it in tools/pin-audit/allowlist.txt and it equals no template with its holes filled")
       val () =
         if hints then let
           val () = print! ("   sha256 ")
           val () = print_range(hash_text, 0, 64)
           val () = println! ()
           val () = println! ("   the line to put in tools/pin-audit/allowlist.txt of bats-lang/repository-prototype first (a pull request there, merged before this one), the hash of this file (the commit and the comment of each pinned uses: line blanked, so not what sha256sum prints for a file with pins) as the next hash:")
           val () = print! ("   ")
         in allowlist_print_next(allowlist_text, allowlist_len, repository_text, repository_start, repository_end, path_text, path_start, path_end, hash_text) end
         else ()
     in Column_not_canonical() end): column
  val () = $A.drop<byte>(template_name_frozen, template_name_view)
  val () = $A.free<byte>($A.thaw<byte>(template_name_frozen))
in verdict_column end

(* The file at the path full_text[0, full_len), which is path_text[path_start, path_end) of the repository
   repository_text[repository_start, repository_end): read (at most 524288 bytes), hashed and judged; with hints, a
   file not canonical is followed by the allowlist line that would make it so (bats-lang/repository-prototype#603) *)
fn _read_judge {repository_loc,path_loc,full_loc,allowlist_loc:agz}{repository_start,repository_end,path_start,path_end,full_len,allowlist_len:nat | repository_start <= repository_end; repository_end - repository_start <= 255; repository_end <= 524288; path_start <= path_end; path_end - path_start <= 255; path_end <= 524288; full_len < 524288; allowlist_len <= 524288}
  (repository_text: !$A.borrow(byte, repository_loc, 524288), repository_start: int repository_start, repository_end: int repository_end,
   path_text: !$A.borrow(byte, path_loc, 524288), path_start: int path_start, path_end: int path_end,
   full_text: !$A.borrow(byte, full_loc, 524288), full_len: int full_len,
   allowlist_text: !$A.borrow(byte, allowlist_loc, 524288), allowlist_len: int allowlist_len,
   hints: bool, offenders: !$B.sized_rope, counts: tally): tally = let
  var content : $B.builder(0) = $B.create()
  val @(ended, why) = read_file(full_text, full_len, content)
  val @(content_array, content_len) = $B.to_arr(content)
in
  case+ ended of
  | Read_whole() => let
      val @(content_frozen, content_view) = $A.freeze<byte>(content_array)
      (* a relock moves only pins, so the hash is of the file with its pins blanked (keyword: pin-audit blanked pins) *)
      val @(blanked_array, blanked_len) = pins_blanked(content_view, content_len)
      val hex = sha256_hex(blanked_array, blanked_len)
      val () = $A.free<byte>(blanked_array)
      val @(hash_frozen, hash_view) = $A.freeze<byte>(hex)
      val file_column = _verdict(repository_text, repository_start, repository_end, path_text, path_start, path_end, content_view, content_len, hash_view, allowlist_text, allowlist_len, hints, offenders)
      val () = $A.drop<byte>(content_frozen, content_view)
      val () = $A.free<byte>($A.thaw<byte>(content_frozen))
      val () = $A.drop<byte>(hash_frozen, hash_view)
      val () = $A.free<byte>($A.thaw<byte>(hash_frozen))
    in _bump(counts, file_column) end
  | Read_too_long() => let
      val () = $A.free<byte>(content_array)
      val () = _file_error(repository_text, repository_start, repository_end, path_text, path_start, path_end)
      val () = println! ("over the bound: the file is longer than the 524288 bytes the audit reads, so it is not compared")
    in _bump(counts, Column_over_bound()) end
  | Read_failed() => let
      val () = $A.free<byte>(content_array)
      val () = _file_error(repository_text, repository_start, repository_end, path_text, path_start, path_end)
      val () = println! ("unreadable: ", why)
    in _bump(counts, Column_unreadable()) end
end

(* The file path_text[path_start, path_end) of the clone of repository_text[repository_start, repository_end), at most 255 bytes of path
   and of name: read (at most 524288 bytes), hashed and judged *)
fn _audit_file_in {repository_loc,path_loc,allowlist_loc:agz}{repository_start,repository_end,path_start,path_end,allowlist_len:nat | repository_start <= repository_end; repository_end - repository_start <= 255; repository_end <= 524288; path_start <= path_end; path_end - path_start <= 255; path_end <= 524288; allowlist_len <= 524288}
  (repository_text: !$A.borrow(byte, repository_loc, 524288), repository_start: int repository_start, repository_end: int repository_end,
   path_text: !$A.borrow(byte, path_loc, 524288), path_start: int path_start, path_end: int path_end,
   symlink: bool, allowlist_text: !$A.borrow(byte, allowlist_loc, 524288), allowlist_len: int allowlist_len,
   offenders: !$B.sized_rope, counts: tally): tally =
  if symlink then let
    val () = _file_error(repository_text, repository_start, repository_end, path_text, path_start, path_end)
    val no_hash = $A.alloc<byte>(64)
    val @(no_hash_frozen, no_hash_view) = $A.freeze<byte>(no_hash)
    val () = _offender(offenders, path_text, path_start, path_end, no_hash_view, false)
    val () = $A.drop<byte>(no_hash_frozen, no_hash_view)
    val () = $A.free<byte>($A.thaw<byte>(no_hash_frozen))
    val () = println! ("not canonical: it is a symbolic link (git mode 120000), which no template or hash describes")
  in _bump(counts, Column_not_canonical()) end
  else let
    var clone_path : $B.builder(0) = $B.create()
    val () = $B.bput(clone_path, "audit-clones/")
    val () = put_range(repository_text, repository_start, repository_end, clone_path)
    val () = $B.bput(clone_path, "/")
    val () = put_range(path_text, path_start, path_end, clone_path)
    val @(clone_array, clone_len) = $B.to_arr(clone_path)
    val @(clone_frozen, clone_view) = $A.freeze<byte>(clone_array)
    val counts_after = _read_judge(repository_text, repository_start, repository_end, path_text, path_start, path_end, clone_view, clone_len, allowlist_text, allowlist_len, false, offenders, counts)
    val () = $A.drop<byte>(clone_frozen, clone_view)
    val () = $A.free<byte>($A.thaw<byte>(clone_frozen))
  in counts_after end

(* The workflow file path_text[path_start, path_end) of the repository repository_text[repository_start, repository_end) *)
fn _audit_file {repository_loc,path_loc,allowlist_loc:agz}{repository_start,repository_end,path_start,path_end,allowlist_len:nat | repository_start <= repository_end; repository_end - repository_start <= 255; repository_end <= 524288; path_start <= path_end; path_end <= 524288; allowlist_len <= 524288}
  (repository_text: !$A.borrow(byte, repository_loc, 524288), repository_start: int repository_start, repository_end: int repository_end,
   path_text: !$A.borrow(byte, path_loc, 524288), path_start: int path_start, path_end: int path_end,
   symlink: bool, allowlist_text: !$A.borrow(byte, allowlist_loc, 524288), allowlist_len: int allowlist_len,
   offenders: !$B.sized_rope, counts: tally): tally =
  if path_end - path_start > 255 then let
    val () = _file_error(repository_text, repository_start, repository_end, path_text, path_start, path_end)
    val () = println! ("over the bound: its path is ", path_end - path_start, " bytes, longer than the 255 the audit will put in a path")
  in _bump(counts, Column_over_bound()) end
  else _audit_file_in(repository_text, repository_start, repository_end, path_text, path_start, path_end, symlink, allowlist_text, allowlist_len, offenders, counts)

(* ============================================================
   One repository
   ============================================================ *)

(* Whether repository_text[repository_start, repository_end) is a name the clone's path can hold: letters, digits,
   '.', '_' and '-', and not "." or "..". It goes into arguments, never a
   shell, and into audit-clones/<name>. *)
fn _name_ok {repository_loc:agz}{repository_start,repository_end:nat | repository_start <= repository_end; repository_end <= 524288}
  (repository_text: !$A.borrow(byte, repository_loc, 524288), repository_start: int repository_start, repository_end: int repository_end): bool =
  if repository_end <= repository_start then false
  else if class_end(repository_text, repository_end, repository_start, Class_name()) < repository_end then false
  else if line_is(repository_text, repository_start, repository_end, ".") then false
  else if line_is(repository_text, repository_start, repository_end, "..") then false
  else true

(* The annotation that names the repository, ready for its message *)
fn _repository_error {repository_loc:agz}{repository_start,repository_end:nat | repository_start <= repository_end; repository_end <= 524288}
  (repository_text: !$A.borrow(byte, repository_loc, 524288), repository_start: int repository_start, repository_end: int repository_end): void = let
  val () = print! ("::error title=pin audit::")
  val () = print_range(repository_text, repository_start, repository_end)
in print! (": ") end

fn _clone_argv {repository_loc:agz}{repository_start,repository_end:nat | repository_start <= repository_end; repository_end - repository_start <= 255; repository_end <= 524288}
  (repository_text: !$A.borrow(byte, repository_loc, 524288), repository_start: int repository_start, repository_end: int repository_end): $L.listv($P.arg_entry) =
  $L.list_vt_cons(arg_text("clone"),
  $L.list_vt_cons(arg_text("--quiet"),
  $L.list_vt_cons(arg_text("--depth"),
  $L.list_vt_cons(arg_text("1"),
  $L.list_vt_cons(arg_text("--"),
  $L.list_vt_cons(arg_range("https://github.com/bats-lang/", repository_text, repository_start, repository_end, ".git"),
  $L.list_vt_cons(arg_range("audit-clones/", repository_text, repository_start, repository_end, ""),
    $L.list_vt_nil())))))))

(* The records of the listing of .github/workflows in the clone *)
fn _tree_argv {repository_loc:agz}{repository_start,repository_end:nat | repository_start <= repository_end; repository_end - repository_start <= 255; repository_end <= 524288}
  (repository_text: !$A.borrow(byte, repository_loc, 524288), repository_start: int repository_start, repository_end: int repository_end): $L.listv($P.arg_entry) =
  $L.list_vt_cons(arg_text("-C"),
  $L.list_vt_cons(arg_range("audit-clones/", repository_text, repository_start, repository_end, ""),
  $L.list_vt_cons(arg_text("ls-tree"),
  $L.list_vt_cons(arg_text("-z"),
  $L.list_vt_cons(arg_text("HEAD"),
  $L.list_vt_cons(arg_text(".github/workflows/"),
  $L.list_vt_cons(arg_text(".github/ISSUE_TEMPLATE/"),
    $L.list_vt_nil())))))))

(* Every record of listing_text[0, listing_len) from i, `<mode> <type> <object>\t<path>` and a
   zero byte (git ls-tree -z): a blob whose path ends in .yml or .yaml is a
   workflow file. A record not of that form is an error of the repository. *)
fun _records {repository_loc,listing_loc,allowlist_loc:agz}{repository_start,repository_end,listing_len,allowlist_len:nat | repository_start <= repository_end; repository_end - repository_start <= 255; repository_end <= 524288; listing_len <= 524288; allowlist_len <= 524288}{i:nat | i <= listing_len} .<listing_len - i>.
  (repository_text: !$A.borrow(byte, repository_loc, 524288), repository_start: int repository_start, repository_end: int repository_end,
   listing_text: !$A.borrow(byte, listing_loc, 524288), listing_len: int listing_len, i: int i,
   allowlist_text: !$A.borrow(byte, allowlist_loc, 524288), allowlist_len: int allowlist_len,
   offenders: !$B.sized_rope, counts: tally): tally = let
  val j = find_byte(listing_text, listing_len, i, 0)
  val tab_at = find_byte(listing_text, j, i, 9)
  val first_space = find_byte(listing_text, tab_at, i, 32)
  val counts_after =
    (if j <= i then counts
     else if tab_at >= j then let
       val () = _repository_error(repository_text, repository_start, repository_end)
     in (println! ("a record of the workflow listing has no tab"); _bump(counts, Column_repository())) end
     else if first_space + 1 > tab_at then let
       val () = _repository_error(repository_text, repository_start, repository_end)
     in (println! ("a record of the workflow listing has no type"); _bump(counts, Column_repository())) end
     else let
       val second_space = find_byte(listing_text, tab_at, first_space + 1, 32)
       val blob = line_is(listing_text, first_space + 1, second_space, "blob")
       val path_at = tab_at + 1
       val yml = (if j - 4 >= path_at then lit_step(listing_text, j, j - 4, ".yml") >= 0 else false): bool
       val yaml = (if j - 5 >= path_at then lit_step(listing_text, j, j - 5, ".yaml") >= 0 else false): bool
       val issue = (lit_step(listing_text, j, path_at, ".github/ISSUE_TEMPLATE/") >= 0): bool
     in
       if (blob && (yml || yaml)) || issue then _audit_file(repository_text, repository_start, repository_end, listing_text, path_at, j, line_is(listing_text, i, first_space, "120000"), allowlist_text, allowlist_len, offenders, counts)
       else counts
     end): tally
in
  if j >= listing_len then counts_after else _records(repository_text, repository_start, repository_end, listing_text, listing_len, j + 1, allowlist_text, allowlist_len, offenders, counts_after)
end

(* ============================================================
   The required workflow files (bats-lang/repository-prototype#487)
   ============================================================ *)

(* Whether the listing listing_text[0, listing_len) from i has a record whose path is
   required_text[start, stop) *)
fun _has_record {listing_loc,required_loc:agz}{listing_len:nat | listing_len <= 524288}{i:nat | i <= listing_len}{start,stop:nat | start <= stop; stop <= 524288} .<listing_len - i>.
  (listing_text: !$A.borrow(byte, listing_loc, 524288), listing_len: int listing_len, i: int i,
   required_text: !$A.borrow(byte, required_loc, 524288), start: int start, stop: int stop): bool = let
  val j = find_byte(listing_text, listing_len, i, 0)
  val tab_at = find_byte(listing_text, j, i, 9)
  val same =
    (if j <= i then false
     else if tab_at >= j then false
     else if j - (tab_at + 1) = stop - start then range_eq(listing_text, tab_at + 1, j, required_text, start)
     else false): bool
in
  if same then true
  else if j >= listing_len then false
  else _has_record(listing_text, listing_len, j + 1, required_text, start, stop)
end

(* Every line of the required list required_text[0, required_len) from i: a path that is not a
   comment (a line that starts with "#") must be a record of the listing, else it is a file
   missing, said, offered to the ticket without a hash, and counted as not canonical *)
fun _require_lines {repository_loc,listing_loc,required_loc:agz}{repository_start,repository_end,listing_len,required_len:nat | repository_start <= repository_end; repository_end <= 524288; listing_len <= 524288; required_len <= 524288}{i:nat | i <= required_len} .<required_len - i>.
  (repository_text: !$A.borrow(byte, repository_loc, 524288), repository_start: int repository_start, repository_end: int repository_end,
   listing_text: !$A.borrow(byte, listing_loc, 524288), listing_len: int listing_len,
   required_text: !$A.borrow(byte, required_loc, 524288), required_len: int required_len, i: int i,
   offenders: !$B.sized_rope, counts: tally): tally = let
  val j = line_end(required_text, required_len, i)
  val counts_after =
    (if j <= i then counts
     else if byte2int0($A.read<byte>(required_text, i)) = 35 then counts
     else if _has_record(listing_text, listing_len, 0, required_text, i, j) then counts
     else let
       val () = _file_error(repository_text, repository_start, repository_end, required_text, i, j)
       val no_hash = $A.alloc<byte>(64)
       val @(no_hash_frozen, no_hash_view) = $A.freeze<byte>(no_hash)
       val () = _offender(offenders, required_text, i, j, no_hash_view, false)
       val () = $A.drop<byte>(no_hash_frozen, no_hash_view)
       val () = $A.free<byte>($A.thaw<byte>(no_hash_frozen))
       val () = println! ("missing: tools/pin-audit/required.txt lists it as a file every repository has; add the template of that name")
     in _bump(counts, Column_not_canonical()) end): tally
in
  if j >= required_len then counts_after
  else _require_lines(repository_text, repository_start, repository_end, listing_text, listing_len, required_text, required_len, j + 1, offenders, counts_after)
end

(* The files tools/pin-audit/required.txt lists, each a record of the listing or a failure *)
fn _require {repository_loc,listing_loc:agz}{repository_start,repository_end,listing_len:nat | repository_start <= repository_end; repository_end <= 524288; listing_len <= 524288}
  (repository_text: !$A.borrow(byte, repository_loc, 524288), repository_start: int repository_start, repository_end: int repository_end,
   listing_text: !$A.borrow(byte, listing_loc, 524288), listing_len: int listing_len,
   offenders: !$B.sized_rope, counts: tally): tally = let
  var required : $B.builder(0) = $B.create()
  val @(ended, why) = read_constant("tools/pin-audit/required.txt", required)
  val @(required_array, required_len) = $B.to_arr(required)
  val @(required_frozen, required_view) = $A.freeze<byte>(required_array)
  val counts_after =
    (case+ ended of
     | Read_whole() => _require_lines(repository_text, repository_start, repository_end, listing_text, listing_len, required_view, required_len, 0, offenders, counts)
     | Read_too_long() => let
         val () = _repository_error(repository_text, repository_start, repository_end)
       in (println! ("tools/pin-audit/required.txt is longer than the audit reads"); _bump(counts, Column_repository())) end
     | Read_failed() => let
         val () = _repository_error(repository_text, repository_start, repository_end)
       in (println! ("tools/pin-audit/required.txt could not be read: ", why); _bump(counts, Column_repository())) end): tally
  val () = $A.drop<byte>(required_frozen, required_view)
  val () = $A.free<byte>($A.thaw<byte>(required_frozen))
in counts_after end

(* The clone of repository_text[repository_start, repository_end) and its files *)
fn _audit_clone {repository_loc,allowlist_loc:agz}{repository_start,repository_end,allowlist_len:nat | repository_start <= repository_end; repository_end - repository_start <= 255; repository_end <= 524288; allowlist_len <= 524288}
  (repository_text: !$A.borrow(byte, repository_loc, 524288), repository_start: int repository_start, repository_end: int repository_end,
   allowlist_text: !$A.borrow(byte, allowlist_loc, 524288), allowlist_len: int allowlist_len,
   offenders: !$B.sized_rope, counts: tally): tally = let
  var listing : $B.builder(0) = $B.create()
  val ended = run_into("git", _tree_argv(repository_text, repository_start, repository_end), listing)
  val @(listing_array, listing_len) = $B.to_arr(listing)
  val @(listing_frozen, listing_view) = $A.freeze<byte>(listing_array)
  val counts_after =
    (case+ ended of
     | Read_whole() =>
         _require(repository_text, repository_start, repository_end, listing_view, listing_len, offenders,
           _records(repository_text, repository_start, repository_end, listing_view, listing_len, 0, allowlist_text, allowlist_len, offenders, counts))
     | Read_too_long() => let
         val () = _repository_error(repository_text, repository_start, repository_end)
       in (println! ("over the bound: the list of workflow files is longer than the 524288 bytes the audit reads"); _bump(counts, Column_over_bound())) end
     | Read_failed() => let
         val () = _repository_error(repository_text, repository_start, repository_end)
       in (println! ("git ls-tree could not list .github/workflows"); _bump(counts, Column_repository())) end): tally
  val () = $A.drop<byte>(listing_frozen, listing_view)
  val () = $A.free<byte>($A.thaw<byte>(listing_frozen))
in counts_after end

(* The argument list of `bats check-pins --discover`, which runs with the clone as its working
   directory, as the compiler of this checkout's .github/bats-version (the one on PATH) runs it for
   a repository's own CI *)
fn _check_pins_argv (): $L.listv($P.arg_entry) =
  $L.list_vt_cons(arg_text("check-pins"),
  $L.list_vt_cons(arg_text("--discover"),
    $L.list_vt_nil()))

(* bats check-pins --discover in the clone of repository_text[repository_start, repository_end): its standard output is printed under the
   repository's name, and a run that does not succeed prints process's message (its standard error among it) and is a failure of the repository *)
fn _check_pins {repository_loc:agz}{repository_start,repository_end:nat | repository_start <= repository_end; repository_end - repository_start <= 255; repository_end <= 524288}
  (repository_text: !$A.borrow(byte, repository_loc, 524288), repository_start: int repository_start, repository_end: int repository_end, counts: tally): tally = let
  val () = println! ("   bats check-pins --discover:")
  val () = fileref_flush(stdout_ref)
  var checked : $B.builder(0) = $B.create()
  var clone : $B.builder(0) = $B.create()
  val () = $B.bput(clone, "audit-clones/")
  val () = put_range(repository_text, repository_start, repository_end, clone)
  val ended = run_into_in(clone, "bats", _check_pins_argv(), checked)
  val @(checked_array, checked_len) = $B.to_arr(checked)
  val @(checked_frozen, checked_view) = $A.freeze<byte>(checked_array)
  val () = print_range(checked_view, 0, checked_len)
  val () = $A.drop<byte>(checked_frozen, checked_view)
  val () = $A.free<byte>($A.thaw<byte>(checked_frozen))
in
  if is_whole(ended) then counts
  else let
    val () = _repository_error(repository_text, repository_start, repository_end)
  in (println! ("bats check-pins --discover failed: a CI input of the repository is not pinned, the checker could not run, or its output is longer than the 524288 bytes the audit reads"); _bump(counts, Column_repository())) end
end

(* Audits repository_text[repository_start, repository_end): its files counted into counts *)
fn _audit_one {repository_loc,allowlist_loc:agz}{repository_start,repository_end,allowlist_len:nat | repository_start <= repository_end; repository_end - repository_start <= 255; repository_end <= 524288; allowlist_len <= 524288}
  (repository_text: !$A.borrow(byte, repository_loc, 524288), repository_start: int repository_start, repository_end: int repository_end,
   allowlist_text: !$A.borrow(byte, allowlist_loc, 524288), allowlist_len: int allowlist_len,
   offenders: !$B.sized_rope, counts: tally): tally =
  if ~_name_ok(repository_text, repository_start, repository_end) then let
    val () = _repository_error(repository_text, repository_start, repository_end)
  in (println! ("the repository's name is not one the audit will put in a path"); _bump(counts, Column_repository())) end
  else let
    val cloned = run_ok("git", _clone_argv(repository_text, repository_start, repository_end))
  in
    if ~cloned then let
      val () = _repository_error(repository_text, repository_start, repository_end)
    in (println! ("cannot be cloned"); _bump(counts, Column_repository())) end
    else let
      val @(files_before, _, _, _, _, _, _) = counts
      val counts_pinned = _check_pins(repository_text, repository_start, repository_end, counts)
      val counts_after = _audit_clone(repository_text, repository_start, repository_end, allowlist_text, allowlist_len, offenders, counts_pinned)
      val @(files_after, _, _, _, _, _, _) = counts_after
      val () = if files_after = files_before then println! ("   no workflow files") else ()
    in counts_after end
  end

(* The path audit-clones/<repository><suffix> as the array of a builder and its length *)
fn _clone_side_path {repository_loc:agz}{repository_start,repository_end:nat | repository_start <= repository_end; repository_end - repository_start <= 255; repository_end <= 524288}{suffix_len:nat | suffix_len <= 16}
  (repository_text: !$A.borrow(byte, repository_loc, 524288), repository_start: int repository_start, repository_end: int repository_end, suffix: string suffix_len): path_text = let
  var side_path : $B.builder(0) = $B.create()
  val () = $B.bput(side_path, "audit-clones/")
  val () = put_range(repository_text, repository_start, repository_end, side_path)
  val () = $B.bput(side_path, suffix)
  val @(side_array, side_len) = $B.to_arr(side_path)
in @(side_array, side_len) end

(* The offenders of a repository (lines `<path><tab><sha256>`, in the rope) given to its ticket, through a file of
   the clone's side (a rope is read back as an array); whether the ticket was filed *)
fn _file_offenders {repository_loc,commit_loc:agz}{repository_start,repository_end:nat | repository_start <= repository_end; repository_end - repository_start <= 255; repository_end <= 524288}
  (repository_text: !$A.borrow(byte, repository_loc, 524288), repository_start: int repository_start, repository_end: int repository_end,
   commit_text: !$A.borrow(byte, commit_loc, 524288), offenders: $B.sized_rope): bool = let
  val written = write_rope(_clone_side_path(repository_text, repository_start, repository_end, ".offenders"), offenders)
  val @(read_array, read_len) = _clone_side_path(repository_text, repository_start, repository_end, ".offenders")
  val @(read_frozen, read_view) = $A.freeze<byte>(read_array)
  var listed : $B.builder(0) = $B.create()
  val @(ended, _) = read_file(read_view, read_len, listed)
  val () = $A.drop<byte>(read_frozen, read_view)
  val () = $A.free<byte>($A.thaw<byte>(read_frozen))
  val @(listed_array, listed_len) = $B.to_arr(listed)
  val @(listed_frozen, listed_view) = $A.freeze<byte>(listed_array)
  val filed =
    (case+ ended of
     | Read_whole() => if written then file_ticket(repository_text, repository_start, repository_end, listed_view, listed_len, commit_text) else false
     | Read_too_long() => false
     | Read_failed() => false): bool
  val () = $A.drop<byte>(listed_frozen, listed_view)
  val () = $A.free<byte>($A.thaw<byte>(listed_frozen))
in filed end

(* Every name in names_text[0, names_len) from i, one on each line: audited with the counts
   going on from counts, the failing ones going into failing. A name over 255
   bytes is a failure of its own, said and counted. With tickets, a repository that has a file
   not canonical gets its ticket (commit_text: the commit of this checkout). *)
fun _audit_names {names_loc,allowlist_loc,skip_loc,commit_loc:agz}{names_len,allowlist_len,skip_len:nat | names_len <= 524288; allowlist_len <= 524288; skip_len <= 524288}{i:nat | i <= names_len} .<names_len - i>.
  (names_text: !$A.borrow(byte, names_loc, 524288), names_len: int names_len, i: int i,
   allowlist_text: !$A.borrow(byte, allowlist_loc, 524288), allowlist_len: int allowlist_len,
   skip_text: !$A.borrow(byte, skip_loc, 524288), skip_len: int skip_len,
   tickets: bool, commit_text: !$A.borrow(byte, commit_loc, 524288),
   failing: !$B.sized_rope, skipped: !$B.sized_rope, audited: int, skipped_count: int, counts: tally): @(int, int, tally) = let
  val j = line_end(names_text, names_len, i)
  val @(audited2, skipped_count2, counts_after) =
    (if j <= i then @(audited, skipped_count, counts)
     else if skiplist_has(skip_text, skip_len, names_text, i, j) then let
       val () = (print! ("== "); print_range(names_text, i, j); println! (": skipped, listed in tools/pin-audit/skipped.txt (not cloned, no ticket)"))
       val () = $B.sized_rope_put(skipped, 32)
       val () = $B.sized_rope_copy(skipped, names_text, i, j)
     in @(audited + 1, skipped_count + 1, counts) end
     else let
       val () = (print! ("== "); print_range(names_text, i, j); println! ())
       val before = _failures(counts)
       val offenders = $B.sized_rope_create()
       val counts_audited =
         (if j - i <= 255 then _audit_one(names_text, i, j, allowlist_text, allowlist_len, offenders, counts)
          else let
            val () = _repository_error(names_text, i, j)
          in (println! ("the repository's name is ", j - i, " bytes, longer than the 255 the audit will put in a path"); _bump(counts, Column_repository())) end): tally
       val @(_, _, _, not_canonical_before, _, _, _) = counts
       val @(_, _, _, not_canonical_after, _, _, _) = counts_audited
       val counts_filed =
         (if j - i <= 255 then
            (if tickets && not_canonical_after > not_canonical_before then
               (if _file_offenders(names_text, i, j, commit_text, offenders) then counts_audited
                else _bump(counts_audited, Column_repository()))
             else let
               val () = $B.rope_sized_list_free($B.sized_rope_chunks(offenders))
             in counts_audited end)
          else let
            val () = $B.rope_sized_list_free($B.sized_rope_chunks(offenders))
          in counts_audited end): tally
       val () =
         if _failures(counts_filed) > before then let
           val () = $B.sized_rope_put(failing, 32)
         in $B.sized_rope_copy(failing, names_text, i, j) end
         else ()
     in @(audited + 1, skipped_count, counts_filed) end): @(int, int, tally)
in
  if j >= names_len then @(audited2, skipped_count2, counts_after) else _audit_names(names_text, names_len, j + 1, allowlist_text, allowlist_len, skip_text, skip_len, tickets, commit_text, failing, skipped, audited2, skipped_count2, counts_after)
end

(* ============================================================
   The organisation
   ============================================================ *)

(* The organisation's non-archived repositories: gh's own jq keeps the names *)
fn _list_argv (): $L.listv($P.arg_entry) =
  $L.list_vt_cons(arg_text("api"),
  $L.list_vt_cons(arg_text("--paginate"),
  $L.list_vt_cons(arg_text("orgs/bats-lang/repos"),
  $L.list_vt_cons(arg_text("--jq"),
  $L.list_vt_cons(arg_text(".[] | select(.archived == false) | .name"),
    $L.list_vt_nil())))))

(* The audit of the names in names_text[0, names_len) with the allowlist allowlist_text[0, allowlist_len): the
   status of the run *)
fn _audit_all {names_loc,allowlist_loc,skip_loc,commit_loc:agz}{names_len,allowlist_len,skip_len:nat | names_len <= 524288; allowlist_len <= 524288; skip_len <= 524288}
  (names_text: !$A.borrow(byte, names_loc, 524288), names_len: int names_len,
   allowlist_text: !$A.borrow(byte, allowlist_loc, 524288), allowlist_len: int allowlist_len,
   skip_text: !$A.borrow(byte, skip_loc, 524288), skip_len: int skip_len,
   tickets: bool, commit_text: !$A.borrow(byte, commit_loc, 524288),
   entries: int, bad_entries: int, skip_entries: int, bad_skip_entries: int, templates: int, bad_templates: int): int = let
  var failing : $B.sized_rope = $B.sized_rope_create()
  var skipped : $B.sized_rope = $B.sized_rope_create()
  val @(audited, skipped_count, counts) = _audit_names(names_text, names_len, 0, allowlist_text, allowlist_len, skip_text, skip_len, tickets, commit_text, failing, skipped, 0, 0, @(0, 0, 0, 0, 0, 0, 0))
  val @(files, hashed, templated, not_canonical, over_bound, unreadable, repository_errors) = counts
  val () = print! ("== ", audited, " repositories, ", files, " workflow files: ", hashed, " passed by an allowlisted hash, ",
                     templated, " passed by a template, ", not_canonical, " not canonical, ", over_bound, " over the bound, ",
                     unreadable, " unreadable; ", repository_errors, " repository errors")
  val () = print! ("; skipped (tools/pin-audit/skipped.txt): ", skipped_count)
  val () = print_rope(skipped)
  val () = println! ()
  val () = println! ("== allowlist: ", entries, " entries, ", bad_entries, " failing; skip list: ", skip_entries, " entries, ", bad_skip_entries, " failing; templates: ", templates, " read, ", bad_templates, " failing")
  val failing_text = failing
  val failed = _failures(counts) > 0 || bad_entries > 0 || bad_skip_entries > 0 || bad_templates > 0 || audited = 0 || templates = 0: bool
  val () =
    if _failures(counts) > 0 then let
      val () = print! ("== failing repositories:")
      val () = print_rope(failing_text)
    in println! () end
    else discard_rope(failing_text)
  val () = if audited = 0 then println! ("::error title=pin audit::the list held no repository") else ()
  val () = if templates = 0 then println! ("::error title=pin audit::no template was read") else ()
in if failed then 1 else 0 end

(* ============================================================
   The files a pull request changes (bats-lang/repository-prototype#603, keyword: canonical-files)
   ============================================================ *)

(* Whether the path text[start, stop) is a file the audit judges: directly in .github/workflows and ending in .yml or
   .yaml, or directly in .github/ISSUE_TEMPLATE (the files the audit of a clone lists, as _records reads them) *)
fn _judged_path {l:agz}{n:pos}{start,stop:nat | start <= stop; stop <= n}
  (text: !$A.borrow(byte, l, n), start: int start, stop: int stop): bool = let
  val workflows = lit_step(text, stop, start, ".github/workflows/")
  val issues = lit_step(text, stop, start, ".github/ISSUE_TEMPLATE/")
in
  if workflows >= 0 then
    (if workflows >= stop then false
     else if find_byte(text, stop, workflows, 47) < stop then false
     else if stop - 4 >= workflows then
       (if lit_step(text, stop, stop - 4, ".yml") >= 0 then true
        else if stop - 5 >= workflows then lit_step(text, stop, stop - 5, ".yaml") >= 0
        else false)
     else false)
  else if issues >= 0 then
    (if issues >= stop then false else find_byte(text, stop, issues, 47) >= stop)
  else false
end

(* The changed file path_text[path_start, path_end) of the head in head_text[0, head_len) (a directory and a slash): judged
   as it is there, with hints; a file the head does not have (deleted, or renamed away) is not judged *)
fn _check_file {repository_loc,head_loc,path_loc,allowlist_loc:agz}{repository_start,repository_end,head_len,path_start,path_end,allowlist_len:nat | repository_start <= repository_end; repository_end - repository_start <= 255; repository_end <= 524288; head_len < 4096; path_start <= path_end; path_end - path_start <= 255; path_end <= 524288; allowlist_len <= 524288}
  (repository_text: !$A.borrow(byte, repository_loc, 524288), repository_start: int repository_start, repository_end: int repository_end,
   head_text: !$A.borrow(byte, head_loc, 524288), head_len: int head_len,
   path_text: !$A.borrow(byte, path_loc, 524288), path_start: int path_start, path_end: int path_end,
   allowlist_text: !$A.borrow(byte, allowlist_loc, 524288), allowlist_len: int allowlist_len,
   offenders: !$B.sized_rope, counts: tally): tally = let
  var full : $B.builder(0) = $B.create()
  val () = put_range(head_text, 0, head_len, full)
  val () = put_range(path_text, path_start, path_end, full)
  val @(full_array, full_len) = $B.to_arr(full)
  val @(full_frozen, full_view) = $A.freeze<byte>(full_array)
  val counts_after =
    (if ~file_exists(full_view, full_len) then let
       val () = print! ("   ")
       val () = print_range(path_text, path_start, path_end)
       val () = println! (": not in the head (deleted or renamed away), not judged")
     in counts end
     else _read_judge(repository_text, repository_start, repository_end, path_text, path_start, path_end, full_view, full_len, allowlist_text, allowlist_len, true, offenders, counts)): tally
  val () = $A.drop<byte>(full_frozen, full_view)
  val () = $A.free<byte>($A.thaw<byte>(full_frozen))
in counts_after end

(* Every line of the list of changed paths changes_text[0, changes_len) from i: a path the audit judges is checked *)
fun _check_lines {repository_loc,head_loc,changes_loc,allowlist_loc:agz}{repository_start,repository_end,head_len,changes_len,allowlist_len:nat | repository_start <= repository_end; repository_end - repository_start <= 255; repository_end <= 524288; head_len < 4096; changes_len <= 524288; allowlist_len <= 524288}{i:nat | i <= changes_len} .<changes_len - i>.
  (repository_text: !$A.borrow(byte, repository_loc, 524288), repository_start: int repository_start, repository_end: int repository_end,
   head_text: !$A.borrow(byte, head_loc, 524288), head_len: int head_len,
   changes_text: !$A.borrow(byte, changes_loc, 524288), changes_len: int changes_len, i: int i,
   allowlist_text: !$A.borrow(byte, allowlist_loc, 524288), allowlist_len: int allowlist_len,
   offenders: !$B.sized_rope, counts: tally): tally = let
  val j = line_end(changes_text, changes_len, i)
  val counts_after =
    (if j <= i then counts
     else if ~_judged_path(changes_text, i, j) then counts
     else if j - i > 255 then let
       val () = _file_error(repository_text, repository_start, repository_end, changes_text, i, j)
       val () = println! ("over the bound: its path is ", j - i, " bytes, longer than the 255 the audit will put in a path")
     in _bump(counts, Column_over_bound()) end
     else _check_file(repository_text, repository_start, repository_end, head_text, head_len, changes_text, i, j, allowlist_text, allowlist_len, offenders, counts)): tally
in
  if j >= changes_len then counts_after
  else _check_lines(repository_text, repository_start, repository_end, head_text, head_len, changes_text, changes_len, j + 1, allowlist_text, allowlist_len, offenders, counts_after)
end

(* The changed files changes_text[0, changes_len) of the head in head_text[0, head_len) of the repository
   repository_text[0, repository_len), judged; the counts are summarized *)
fn _check_changes {repository_loc,head_loc,changes_loc,allowlist_loc:agz}{repository_len,head_len,changes_len,allowlist_len:nat | repository_len <= 255; head_len < 4096; changes_len <= 524288; allowlist_len <= 524288}
  (repository_text: !$A.borrow(byte, repository_loc, 524288), repository_len: int repository_len,
   head_text: !$A.borrow(byte, head_loc, 524288), head_len: int head_len,
   changes_text: !$A.borrow(byte, changes_loc, 524288), changes_len: int changes_len,
   allowlist_text: !$A.borrow(byte, allowlist_loc, 524288), allowlist_len: int allowlist_len): int = let
  val offenders = $B.sized_rope_create()
  val counts = _check_lines(repository_text, 0, repository_len, head_text, head_len, changes_text, changes_len, 0, allowlist_text, allowlist_len, offenders, @(0, 0, 0, 0, 0, 0, 0))
  val () = $B.rope_sized_list_free($B.sized_rope_chunks(offenders))
  val @(files, hashed, templated, not_canonical, over_bound, unreadable, _) = counts
  val () = print! ("== canonical-files ")
  val () = print_range(repository_text, 0, repository_len)
  val () = println! (": ", files, " changed workflow or issue-template files: ", hashed, " passed by an allowlisted hash, ",
                     templated, " passed by a template, ", not_canonical, " not canonical, ", over_bound, " over the bound, ", unreadable, " unreadable")
in _failures(counts) end

(* The check of the arguments args[0, args_len) from at: `--check <repository> <head directory> <changes file>`, the three
   values each non-empty, nothing after them; where each is *)
fn _check_arguments {l:agz}{n:pos}{args_len:nat | args_len <= n}{at:nat | at <= args_len}{flag_len:nat}
  (args: !$A.borrow(byte, l, n), args_len: int args_len, at: int at, flag: string flag_len)
  : [a,b,c,d,e,f:nat | a <= b; b <= args_len; c <= d; d <= args_len; e <= f; f <= args_len] @(bool, int a, int b, int c, int d, int e, int f) = let
  val s0 = find_byte(args, args_len, at, 0)
in
  if ~line_is(args, at, s0, flag) then @(false, 0, 0, 0, 0, 0, 0)
  else if s0 >= args_len then @(false, 0, 0, 0, 0, 0, 0)
  else let
    val a = s0 + 1
    val b = find_byte(args, args_len, a, 0)
  in
    if b <= a then @(false, 0, 0, 0, 0, 0, 0)
    else if b >= args_len then @(false, 0, 0, 0, 0, 0, 0)
    else let
      val c = b + 1
      val d = find_byte(args, args_len, c, 0)
    in
      if d <= c then @(false, 0, 0, 0, 0, 0, 0)
    else if d >= args_len then @(false, 0, 0, 0, 0, 0, 0)
      else let
        val e = d + 1
        val f = find_byte(args, args_len, e, 0)
      in
        if f <= e then @(false, 0, 0, 0, 0, 0, 0)
        else if f + 1 < args_len then @(false, 0, 0, 0, 0, 0, 0)
        else @(true, a, b, c, d, e, f)
      end
    end
  end
end

(* The check: the allowlist and the templates of the working directory (the default branch of repository-prototype in
   the workflow), the changes file read, every changed workflow or issue-template file judged as it is in the head
   directory: the status, 0 when each passes *)
fn _run_check {arguments_loc:agz}{arguments_len,repository_start,repository_stop,head_start,head_stop,changes_start,changes_stop:nat | repository_start <= repository_stop; repository_stop <= arguments_len; head_start <= head_stop; head_stop <= arguments_len; changes_start <= changes_stop; changes_stop <= arguments_len; arguments_len <= 4096}
  (arguments_view: !$A.borrow(byte, arguments_loc, 4096), arguments_len: int arguments_len,
   repository_start: int repository_start, repository_stop: int repository_stop,
   head_start: int head_start, head_stop: int head_stop, changes_start: int changes_start, changes_stop: int changes_stop): int = let
  var allow : $B.builder(0) = $B.create()
  val @(allow_end, allow_why) = read_constant("tools/pin-audit/allowlist.txt", allow)
  val @(allow_arr, allow_len) = $B.to_arr(allow)
  val @(allow_fz, allow_bv) = $A.freeze<byte>(allow_arr)
  val @(entries, bad_entries) =
    (case+ allow_end of
     | Read_whole() => allowlist_validate(allow_bv, allow_len)
     | Read_too_long() => let
         val () = println! ("::error title=pin audit::the allowlist tools/pin-audit/allowlist.txt is longer than the 524288 bytes the audit reads")
       in @(0, 1) end
     | Read_failed() => let
         val () = println! ("::error title=pin audit::the allowlist tools/pin-audit/allowlist.txt could not be read: ", allow_why)
       in @(0, 1) end): @(int, int)
  val @(templates, bad_templates) = _templates_check()
  var repository_name : $B.builder(0) = $B.create()
  val () = put_range(arguments_view, repository_start, repository_stop, repository_name)
  val @(repository_array, repository_len) = $B.to_arr(repository_name)
  val @(repository_fz, repository_bv) = $A.freeze<byte>(repository_array)
  var head_dir : $B.builder(0) = $B.create()
  val () = put_range(arguments_view, head_start, head_stop, head_dir)
  val () = $B.bput(head_dir, "/")
  val @(head_array, head_len) = $B.to_arr(head_dir)
  val @(head_fz, head_bv) = $A.freeze<byte>(head_array)
  var changes_path : $B.builder(0) = $B.create()
  val () = put_range(arguments_view, changes_start, changes_stop, changes_path)
  val @(changes_path_array, changes_path_len) = $B.to_arr(changes_path)
  val @(changes_path_fz, changes_path_bv) = $A.freeze<byte>(changes_path_array)
  var changes : $B.builder(0) = $B.create()
  val @(changes_end, changes_why) = read_file(changes_path_bv, changes_path_len, changes)
  val @(changes_arr, changes_len) = $B.to_arr(changes)
  val @(changes_fz, changes_bv) = $A.freeze<byte>(changes_arr)
  val failures =
    (case+ allow_end of
     | Read_whole() =>
         (case+ changes_end of
          | Read_whole() =>
              if repository_len > 255 then let
                val () = println! ("::error title=pin audit::the repository's name is ", repository_len, " bytes, longer than the 255 the audit will put in a path")
              in 1 end
              else if ~_name_ok(repository_bv, 0, repository_len) then let
                val () = println! ("::error title=pin audit::the repository's name is not one the audit will put in a path")
              in 1 end
              else if head_len >= 4096 then let
                val () = println! ("::error title=pin audit::the head directory's name is longer than the audit will put in a path")
              in 1 end
              else _check_changes(repository_bv, repository_len, head_bv, head_len, changes_bv, changes_len, allow_bv, allow_len)
          | Read_too_long() => let
              val () = println! ("::error title=pin audit::the list of changed files is longer than the 524288 bytes the audit reads, so it would see part of it")
            in 1 end
          | Read_failed() => let
              val () = println! ("::error title=pin audit::the list of changed files could not be read: ", changes_why)
            in 1 end)
     | Read_too_long() => 1
     | Read_failed() => 1): int
  val () = println! ("== allowlist: ", entries, " entries, ", bad_entries, " failing; templates: ", templates, " read, ", bad_templates, " failing")
  val () = if templates = 0 then println! ("::error title=pin audit::no template was read") else ()
  val () = $A.drop<byte>(changes_fz, changes_bv)
  val () = $A.free<byte>($A.thaw<byte>(changes_fz))
  val () = $A.drop<byte>(changes_path_fz, changes_path_bv)
  val () = $A.free<byte>($A.thaw<byte>(changes_path_fz))
  val () = $A.drop<byte>(head_fz, head_bv)
  val () = $A.free<byte>($A.thaw<byte>(head_fz))
  val () = $A.drop<byte>(repository_fz, repository_bv)
  val () = $A.free<byte>($A.thaw<byte>(repository_fz))
  val () = $A.drop<byte>(allow_fz, allow_bv)
  val () = $A.free<byte>($A.thaw<byte>(allow_fz))
in if failures > 0 || bad_entries > 0 || bad_templates > 0 || templates = 0 then 1 else 0 end

(* ============================================================
   pin_audit --refresh (bats-lang/repository-prototype#899, keyword: pin-audit refresh)

   `--refresh <repository> <head directory> <workflows directory>`: each workflow file of the workflows directory (a path
   under the head directory that is `.github/workflows` or ends in `/.github/workflows`; the files are listed here, one level
   down, `.yml` and `.yaml`, and the part before `.github/workflows` is the root they are judged under) that equals an old
   form of a template, and whose old form has a successor in tools/pin-audit/templates/successors.txt (a line of
   two file names, the old form and the template that replaced it), is rewritten to the successor with the holes
   the file has, by order (the nth hole of the successor takes the value of the nth hole of the old form). A file
   that is the current form, or has no successor, or equals no template is left as it is, and so is a file whose
   old form and successor have not the same kinds of hole in the same order, and so is a file whose successor adds a
   line naming a path of the checkout (`cd <path>`, `working-directory: <path>`, `uses: ./<path>`) that the checkout has
   not under the root (#1039: check-pwa.yml's `cd tests/e2e-waits` written into pwa before pwa#361). A name of
   successors.txt that is not a template file fails the run before any file is changed.
   ============================================================ *)

(* Whether new_text[start, stop) is a line of old_text[0, old_len) from i *)
fun _line_of {new_loc,old_loc:agz}{start,stop:nat | start <= stop; stop <= 524288}{old_len:nat | old_len <= 524288}{i:nat | i <= old_len} .<old_len - i>.
  (new_text: !$A.borrow(byte, new_loc, 524288), start: int start, stop: int stop,
   old_text: !$A.borrow(byte, old_loc, 524288), old_len: int old_len, i: int i): bool = let
  val j = line_end(old_text, old_len, i)
  val here = (if j - i = stop - start then range_eq(new_text, start, stop, old_text, i) else false): bool
in
  if here then true
  else if j >= old_len then false
  else _line_of(new_text, start, stop, old_text, old_len, j + 1)
end

(* Whether the line text[start, stop) is a comment: its first byte that is no space is # *)
fun _comment_line {l:agz}{start,stop:nat | start <= stop; stop <= 524288} .<stop - start>.
  (text: !$A.borrow(byte, l, 524288), start: int start, stop: int stop): bool =
  if start >= stop then false
  else let
    val here = byte2int0($A.read<byte>(text, start))
  in if here = 32 then _comment_line(text, start + 1, stop) else here = 35 end

(* The end of the path that starts at i of text[0, stop): the first space, tab, quote, `)`, `&`, `;` or `|`, or stop *)
fun _path_end {l:agz}{stop:nat | stop <= 524288}{i:nat | i <= stop} .<stop - i>.
  (text: !$A.borrow(byte, l, 524288), stop: int stop, i: int i): [j:nat | i <= j; j <= stop] int j =
  if i >= stop then i
  else let
    val here = byte2int0($A.read<byte>(text, i))
  in
    if here = 32 || here = 9 || here = 34 || here = 39 || here = 41 || here = 38 || here = 59 || here = 124 then i
    else _path_end(text, stop, i + 1)
  end

(* Where a path starts when the line text[start, stop) names one at p (`cd <path>` after a space or a `(`, `working-directory: <path>`,
   `uses: ./<path>`), else ~1 *)
fn _named_at {l:agz}{start,stop:nat | start <= stop; stop <= 524288}{p:nat | start <= p; p < stop}
  (text: !$A.borrow(byte, l, 524288), start: int start, stop: int stop, p: int p): [q:int | q < 0 || (p < q && q <= stop)] int q = let
  val after_cd = lit_step(text, stop, p, "cd ")
  val after_directory = lit_step(text, stop, p, "working-directory: ")
  val after_uses = lit_step(text, stop, p, "uses: ./")
in
  if after_cd >= 0 then
    (if p = start then after_cd
     else let
       val before = byte2int0($A.read<byte>(text, p - 1))
     in if before = 32 || before = 40 then after_cd else ~1 end)
  else if after_directory >= 0 then after_directory
  else if after_uses >= 0 then after_uses
  else ~1
end

(* Whether the checkout has the path text[start, stop) under its root head_text[0, head_len): a file or a directory *)
fn _checkout_has {head_loc,text_loc:agz}{head_len:nat | head_len < 400}{start,stop:nat | start <= stop; stop <= 524288; stop - start <= 255}
  (head_text: !$A.borrow(byte, head_loc, 524288), head_len: int head_len,
   text: !$A.borrow(byte, text_loc, 524288), start: int start, stop: int stop): bool = let
  var full : $B.builder(0) = $B.create()
  val () = put_range(head_text, 0, head_len, full)
  val () = put_range(text, start, stop, full)
  val @(full_array, full_len) = $B.to_arr(full)
  val @(full_frozen, full_view) = $A.freeze<byte>(full_array)
  val has =
    (if file_exists(full_view, full_len) then true
     else (case+ dir_entries(full_view, full_len) of
           | ~$R.err(_) => false
           | ~$R.ok(entries) => let val () = $F.entries_free(entries) in true end)): bool
  val () = $A.drop<byte>(full_frozen, full_view)
  val () = $A.free<byte>($A.thaw<byte>(full_frozen))
in has end

(* The first path from p that the line text[start, stop) names, that is the checkout's (it starts with none of `$`, `/`, `~`, `-`) and
   that the checkout has not, or is longer than 255 bytes: its range, else ~1 and ~1 *)
fun _missing_in_line {head_loc,l:agz}{head_len:nat | head_len < 400}{start,stop:nat | start <= stop; stop <= 524288}{p:nat | start <= p; p <= stop} .<stop - p>.
  (head_text: !$A.borrow(byte, head_loc, 524288), head_len: int head_len,
   text: !$A.borrow(byte, l, 524288), start: int start, stop: int stop, p: int p)
  : [s,e:int | (s < 0 && e < 0) || (0 <= s && s <= e && e <= stop)] @(int s, int e) =
  if p >= stop then @(~1, ~1)
  else let
    val q = _named_at(text, start, stop, p)
  in
    if q < 0 then _missing_in_line(head_text, head_len, text, start, stop, p + 1)
    else let
      val e = _path_end(text, stop, q)
      val first = (if e > q then byte2int0($A.read<byte>(text, q)) else 36): int
      val checkout_path = ~(first = 36 || first = 47 || first = 126 || first = 45)
    in
      if ~checkout_path then _missing_in_line(head_text, head_len, text, start, stop, e)
      else if e - q > 255 then @(q, e)
      else if _checkout_has(head_text, head_len, text, q, e) then _missing_in_line(head_text, head_len, text, start, stop, e)
      else @(q, e)
    end
  end

(* The first path that a line of new_text[0, new_len) from i which is no line of old_text[0, old_len) (a line the successor adds) names
   and the checkout has not: its range, else ~1 and ~1. A comment line names nothing. *)
fun _missing_path {head_loc,new_loc,old_loc:agz}{head_len:nat | head_len < 400}{new_len,old_len:nat | new_len <= 524288; old_len <= 524288}{i:nat | i <= new_len} .<new_len - i>.
  (head_text: !$A.borrow(byte, head_loc, 524288), head_len: int head_len,
   new_text: !$A.borrow(byte, new_loc, 524288), new_len: int new_len, i: int i,
   old_text: !$A.borrow(byte, old_loc, 524288), old_len: int old_len)
  : [s,e:int | (s < 0 && e < 0) || (0 <= s && s <= e && e <= new_len)] @(int s, int e) = let
  val j = line_end(new_text, new_len, i)
  val @(here_start, here_stop) =
    (if _comment_line(new_text, i, j) then @(~1, ~1)
     else if _line_of(new_text, i, j, old_text, old_len, 0) then @(~1, ~1)
     else _missing_in_line(head_text, head_len, new_text, i, j, i))
    : [s,e:int | (s < 0 && e < 0) || (0 <= s && s <= e && e <= new_len)] @(int s, int e)
in
  if here_start >= 0 then @(here_start, here_stop)
  else if j >= new_len then @(~1, ~1)
  else _missing_path(head_text, head_len, new_text, new_len, j + 1, old_text, old_len)
end

(* The path of the template whose file name is name_view[start, stop) (at most 255 bytes), in the templates directory *)
fn _named_template_path {name_loc:agz}{name_n:pos}{start,stop:nat | start <= stop; stop <= name_n; stop - start <= 255}
  (name_view: !$A.borrow(byte, name_loc, name_n), start: int start, stop: int stop): path_text = let
  var path : $B.builder(0) = $B.create()
  val () = $B.bput(path, "tools/pin-audit/templates/")
  val () = put_range(name_view, start, stop, path)
  val @(path_array, path_len) = $B.to_arr(path)
in @(path_array, path_len) end

(* The template at the path, read whole: its bytes and length, and whether it was *)
fn _load_template (path: path_text): [text_loc:agz][text_len:nat | text_len <= 524288] @($A.arr(byte, text_loc, 524288), int text_len, bool) = let
  val @(path_array, path_len) = path
  val @(path_frozen, path_view) = $A.freeze<byte>(path_array)
  var content : $B.builder(0) = $B.create()
  val @(ended, _) = read_file(path_view, path_len, content)
  val () = $A.drop<byte>(path_frozen, path_view)
  val () = $A.free<byte>($A.thaw<byte>(path_frozen))
  val @(content_array, content_len) = $B.to_arr(content)
in
  case+ ended of
  | Read_whole() => @(content_array, content_len, true)
  | Read_too_long() => @(content_array, content_len, false)
  | Read_failed() => @(content_array, content_len, false)
end

(* The line of the text succ_text[0, succ_len) from i whose first word is name_view[0, name_len): the range of its
   second word, else ~1 and ~1 *)
fun _successor {succ_loc,name_loc:agz}{succ_len:nat | succ_len <= 524288}{name_len:nat | name_len <= 255}{i:nat | i <= succ_len} .<succ_len - i>.
  (succ_text: !$A.borrow(byte, succ_loc, 524288), succ_len: int succ_len, i: int i,
   name_view: !$A.borrow(byte, name_loc, 256), name_len: int name_len)
  : [s,e:int | (s < 0 && e < 0) || (0 <= s && s <= e && e <= succ_len)] @(int s, int e) = let
  val stop = line_end(succ_text, succ_len, i)
  val space = find_byte(succ_text, stop, i, 32)
  val @(rest_start, rest_stop) =
    (if stop >= succ_len then @(~1, ~1) else _successor(succ_text, succ_len, stop + 1, name_view, name_len))
    : [s,e:int | (s < 0 && e < 0) || (0 <= s && s <= e && e <= succ_len)] @(int s, int e)
in
  if space - i = name_len then
    (if space < stop then
       (if range_eq(succ_text, i, space, name_view, 0) then @(space + 1, stop) else @(rest_start, rest_stop))
     else @(rest_start, rest_stop))
  else @(rest_start, rest_stop)
end

(* One file of the head, path_text[path_start, path_end): the counts are rewritten, unchanged, left alone and failed *)
fn _refresh_file {head_loc,path_loc,succ_loc:agz}{head_len,path_start,path_end,succ_len:nat | head_len < 400; path_start <= path_end; path_end - path_start <= 255; path_end <= 524288; succ_len <= 524288}
  (head_text: !$A.borrow(byte, head_loc, 524288), head_len: int head_len,
   path_text: !$A.borrow(byte, path_loc, 524288), path_start: int path_start, path_end: int path_end,
   succ_text: !$A.borrow(byte, succ_loc, 524288), succ_len: int succ_len,
   counts: @(int, int, int, int)): @(int, int, int, int) = let
  val @(rewritten, unchanged, left, failed) = counts
  var full : $B.builder(0) = $B.create()
  val () = put_range(head_text, 0, head_len, full)
  val () = put_range(path_text, path_start, path_end, full)
  val @(full_array, full_len) = $B.to_arr(full)
  val @(full_frozen, full_view) = $A.freeze<byte>(full_array)
  var content : $B.builder(0) = $B.create()
  val @(ended, why) = read_file(full_view, full_len, content)
  val @(content_array, content_len) = $B.to_arr(content)
  val @(content_frozen, content_view) = $A.freeze<byte>(content_array)
  val after =
    (case+ ended of
     | Read_too_long() => let
         val () = print_range(path_text, path_start, path_end)
         val () = println! (": failed, the file is longer than the 524288 bytes the audit reads")
       in @(rewritten, unchanged, left, failed + 1) end
     | Read_failed() => let
         val () = print_range(path_text, path_start, path_end)
         val () = println! (": failed, the file of the workflows directory could not be read: ", why)
       in @(rewritten, unchanged, left, failed + 1) end
     | Read_whole() => let
         val name_out = $A.alloc<byte>(256)
         val found = _template_of(content_view, content_len, false, name_out)
         val @(name_frozen, name_view) = $A.freeze<byte>(name_out)
         val result =
           (if found <= 0 then let
              val () = print_range(path_text, path_start, path_end)
              val () = println! (": left alone, equal to no template")
            in @(rewritten, unchanged, left + 1, failed) end
            else let
              val @(successor_start, successor_stop) = _successor(succ_text, succ_len, 0, name_view, found)
            in
              if successor_start < 0 then let
                val () = print_range(path_text, path_start, path_end)
                val () = print! (": unchanged, equal to the template ")
                val () = print_range(name_view, 0, found)
                val () = println!()
              in @(rewritten, unchanged + 1, left, failed) end
              else if successor_stop - successor_start > 255 then let
                val () = print_range(path_text, path_start, path_end)
                val () = println! (": left alone, the name of its successor is longer than 255 bytes")
              in @(rewritten, unchanged, left + 1, failed) end
              else let
                val old_path = _named_template_path(name_view, 0, found)
                val new_path = _named_template_path(succ_text, successor_start, successor_stop)
                val @(old_array, old_len, old_whole) = _load_template(old_path)
                val @(new_array, new_len, new_whole) = _load_template(new_path)
                val @(old_frozen, old_view) = $A.freeze<byte>(old_array)
                val @(new_frozen, new_view) = $A.freeze<byte>(new_array)
                val outcome =
                  (if ~(old_whole && new_whole) then let
                     val () = print_range(path_text, path_start, path_end)
                     val () = println! (": failed, a template of the refresh could not be read whole")
                   in @(rewritten, unchanged, left, failed + 1) end
                   else let
                     val out = $B.sized_rope_create()
                     val filled = template_fill_by_order(new_view, new_len, old_view, old_len, content_view, content_len, out)
                     val @(missing_start, missing_stop) =
                       (if filled then _missing_path(head_text, head_len, new_view, new_len, 0, old_view, old_len) else @(~1, ~1))
                       : [s,e:int | (s < 0 && e < 0) || (0 <= s && s <= e && e <= 524288)] @(int s, int e)
                   in
                       if ~filled then let
                         val () = $B.rope_sized_list_free($B.sized_rope_chunks(out))
                         val () = print_range(path_text, path_start, path_end)
                         val () = println! (": left alone, its form and its successor have not the same holes (kinds or number) in the same order")
                       in @(rewritten, unchanged, left + 1, failed) end
                       else if missing_start >= 0 then let
                         val () = $B.rope_sized_list_free($B.sized_rope_chunks(out))
                         val () = print_range(path_text, path_start, path_end)
                         val () = print! (": left alone, its successor ")
                         val () = print_range(succ_text, successor_start, successor_stop)
                         val () =
                           (if missing_stop - missing_start > 255 then println! (" names a path longer than the 255 bytes the refresh looks for in the checkout")
                            else let
                              val () = print! (" names ")
                              val () = print_range(new_view, missing_start, missing_stop)
                            in println! (", which the checkout has not") end)
                       in @(rewritten, unchanged, left + 1, failed) end
                       else let
                         var target : $B.builder(0) = $B.create()
                         val () = put_range(head_text, 0, head_len, target)
                         val () = put_range(path_text, path_start, path_end, target)
                         val @(target_array, target_len) = $B.to_arr(target)
                         val written = write_rope(@(target_array, target_len), out)
                         val () = print_range(path_text, path_start, path_end)
                       in
                         if written then let
                           val () = print! (": rewritten, from the template ")
                           val () = print_range(name_view, 0, found)
                           val () = print! (" to the template ")
                           val () = print_range(succ_text, successor_start, successor_stop)
                           val () = println!()
                         in @(rewritten + 1, unchanged, left, failed) end
                         else let
                           val () = println! (": failed, the file could not be written")
                         in @(rewritten, unchanged, left, failed + 1) end
                       end
                   end): @(int, int, int, int)
                val () = $A.drop<byte>(new_frozen, new_view)
                val () = $A.free<byte>($A.thaw<byte>(new_frozen))
                val () = $A.drop<byte>(old_frozen, old_view)
                val () = $A.free<byte>($A.thaw<byte>(old_frozen))
              in outcome end
            end): @(int, int, int, int)
         val () = $A.drop<byte>(name_frozen, name_view)
         val () = $A.free<byte>($A.thaw<byte>(name_frozen))
       in result end): @(int, int, int, int)
  val () = $A.drop<byte>(content_frozen, content_view)
  val () = $A.free<byte>($A.thaw<byte>(content_frozen))
  val () = $A.drop<byte>(full_frozen, full_view)
  val () = $A.free<byte>($A.thaw<byte>(full_frozen))
in after end

(* Every line of the list of changed paths changes_text[0, changes_len) from i: a path the audit judges is refreshed *)
fun _refresh_lines {head_loc,changes_loc,succ_loc:agz}{head_len,changes_len,succ_len:nat | head_len < 400; changes_len <= 524288; succ_len <= 524288}{i:nat | i <= changes_len} .<changes_len - i>.
  (head_text: !$A.borrow(byte, head_loc, 524288), head_len: int head_len,
   changes_text: !$A.borrow(byte, changes_loc, 524288), changes_len: int changes_len, i: int i,
   succ_text: !$A.borrow(byte, succ_loc, 524288), succ_len: int succ_len,
   counts: @(int, int, int, int)): @(int, int, int, int) = let
  val j = line_end(changes_text, changes_len, i)
  val counts_after =
    (if j <= i then counts
     else if ~_judged_path(changes_text, i, j) then counts
     else if j - i > 255 then let
       val () = println! ("::error title=pin audit::a changed path of ", j - i, " bytes is longer than the 255 the audit will put in a path")
       val @(rewritten, unchanged, left, failed) = counts
     in @(rewritten, unchanged, left, failed + 1) end
     else _refresh_file(head_text, head_len, changes_text, i, j, succ_text, succ_len, counts)): @(int, int, int, int)
in
  if j >= changes_len then counts_after
  else _refresh_lines(head_text, head_len, changes_text, changes_len, j + 1, succ_text, succ_len, counts_after)
end

(* Whether the template named name_view[start, stop) is a file of the templates directory that is read whole *)
fn _template_readable {name_loc:agz}{name_n:pos}{start,stop:nat | start <= stop; stop <= name_n; stop - start <= 255}
  (name_view: !$A.borrow(byte, name_loc, name_n), start: int start, stop: int stop): bool = let
  val @(array, _, whole) = _load_template(_named_template_path(name_view, start, stop))
  val () = $A.free<byte>(array)
in whole end

(* One name of successors.txt: 0 when it is a template file, else 1 and the error said *)
fn _successor_name_bad {name_loc:agz}{name_n:pos}{start,stop:nat | start <= stop; stop <= name_n}
  (name_view: !$A.borrow(byte, name_loc, name_n), start: int start, stop: int stop): int =
  if stop - start > 255 then let
    val () = println! ("::error title=pin audit::successors.txt: a name longer than 255 bytes")
  in 1 end
  else if _template_readable(name_view, start, stop) then 0
  else let
    val () = print! ("::error title=pin audit::successors.txt: ")
    val () = print_range(name_view, start, stop)
    val () = println! (" is not a template file of tools/pin-audit/templates (or is not read whole)")
  in 1 end

(* The names of successors.txt[0, succ_len) from i that are not a template file of the templates directory: how many (every line has two names) *)
fun _successor_names_bad {succ_loc:agz}{succ_len:nat | succ_len <= 524288}{i:nat | i <= succ_len} .<succ_len - i>.
  (succ_text: !$A.borrow(byte, succ_loc, 524288), succ_len: int succ_len, i: int i): int = let
  val stop = line_end(succ_text, succ_len, i)
  val space = find_byte(succ_text, stop, i, 32)
  val here =
    (if stop <= i then 0
     else if space >= stop then let
       val () = println! ("::error title=pin audit::successors.txt: a line that is not two names")
     in 1 end
     else _successor_name_bad(succ_text, i, space) + _successor_name_bad(succ_text, space + 1, stop)): int
in
  if stop >= succ_len then here
  else here + _successor_names_bad(succ_text, succ_len, stop + 1)
end

(* One entry name of the workflows directory, name_view[0, name_len): a file whose name ends in .yml or .yaml is appended to out as
   the line `.github/workflows/<name>`; 0, or 1 when the name is too long or the list has no room for it (said) *)
fn _list_one {m:nat | m <= 524288}{l:agz}{k:nat | k <= 1024}
  (out: !$B.builder(m) >> $B.builder_v, name_view: !$A.borrow(byte, l, 1024), name_len: int k): int = let
  val yml =
    (if name_len >= 5 then (if lit_step(name_view, name_len, name_len - 4, ".yml") >= 0 then true
                            else if name_len >= 6 then lit_step(name_view, name_len, name_len - 5, ".yaml") >= 0 else false)
     else false): bool
in
  if ~yml then 0
  else if name_len > 255 then let
    val () = println! ("::error title=pin audit::a workflow file name of ", name_len, " bytes is longer than the 255 the audit will put in a path")
  in 1 end
  else if $B.length(out) + 19 + name_len > 524288 then let
    val () = println! ("::error title=pin audit::the workflow files are more than the 524288 bytes the audit lists")
  in 1 end
  else let
    val () = $B.bput(out, ".github/workflows/")
    val () = put_range(name_view, 0, name_len, out)
    val () = $B.put_newline(out)
  in 0 end
end

(* The names of the entries i and after of the workflows directory, listed into out: how many were not listed *)
fun _list_entries {n:nat}{i:nat | i <= n}{m:nat | m <= 524288} .<n - i>.
  (entries: !$F.entries(n), n: int n, i: int i, out: !$B.builder(m) >> $B.builder_v): int =
  if i >= n then 0
  else let
    val name_buffer = $A.alloc<byte>(1024)
    val name_len = $F.entries_name(entries, i, name_buffer, 1024)
    val @(name_frozen, name_view) = $A.freeze<byte>(name_buffer)
    val here = _list_one(out, name_view, name_len)
    val () = $A.drop<byte>(name_frozen, name_view)
    val () = $A.free<byte>($A.thaw<byte>(name_frozen))
  in here + _list_entries(entries, n, i + 1, out) end

(* The workflows directory at path_view[0, path_len) listed into out as `.github/workflows/<name>` lines: how many entries
   were not listed, or 1 and the error said when the directory could not be read *)
fn _list_workflows {l:agz}{n:pos}{m:nat | m <= n; m < 524288}
  (path_view: !$A.borrow(byte, l, n), path_len: int m, out: !$B.builder(0) >> $B.builder_v): int =
  case+ dir_entries(path_view, path_len) of
  | ~$R.err(failure) => let
      val () = println! ("::error title=pin audit::the workflows directory could not be read: ", $F.io_error_text(failure))
    in 1 end
  | ~$R.ok(entries) => let
      val skipped = _list_entries(entries, $F.entries_count(entries), 0, out)
      val () = $F.entries_free(entries)
    in skipped end

(* The workflows directory listed when it is one (rooted), else nothing: how many were not listed *)
fn _list_if {l:agz}{n:pos}{m:nat | m <= n}
  (rooted: bool, path_view: !$A.borrow(byte, l, n), path_len: int m, out: !$B.builder(0) >> $B.builder_v): int =
  if ~rooted then 0
  else if path_len >= 524288 then 1
  else _list_workflows(path_view, path_len, out)

(* The refresh: the successors of the working directory (the default branch of repository-prototype in the workflow), the
   workflows directory listed, every workflow file of it refreshed under its root: the status, 0 when none failed. A
   successors.txt that cannot be read whole fails the run (an empty list would say "unchanged" of every file) *)
fn _run_refresh {arguments_loc:agz}{arguments_len,repository_start,repository_stop,head_start,head_stop,directory_start,directory_stop:nat | repository_start <= repository_stop; repository_stop <= arguments_len; head_start <= head_stop; head_stop <= arguments_len; directory_start <= directory_stop; directory_stop <= arguments_len; arguments_len <= 4096}
  (arguments_view: !$A.borrow(byte, arguments_loc, 4096), arguments_len: int arguments_len,
   repository_start: int repository_start, repository_stop: int repository_stop,
   head_start: int head_start, head_stop: int head_stop, directory_start: int directory_start, directory_stop: int directory_stop): int = let
  var succ : $B.builder(0) = $B.create()
  val @(succ_end, succ_why) = read_constant("tools/pin-audit/templates/successors.txt", succ)
  val @(succ_arr, succ_read_len) = $B.to_arr(succ)
  val succ_whole = (case+ succ_end of | Read_whole() => true | Read_too_long() => false | Read_failed() => false): bool
  val succ_len = (if succ_whole then succ_read_len else 0): [n:nat | n <= 524288] int n
  val @(succ_fz, succ_bv) = $A.freeze<byte>(succ_arr)
  (* the root: what is before `.github/workflows` of the directory (with its slash), the head directory's own when the
     directory is `.github/workflows`; none when the directory is not one *)
  val tail = (if directory_stop - directory_start >= 17 then lit_step(arguments_view, directory_stop, directory_stop - 17, ".github/workflows") >= 0 else false): bool
  val rooted = (if ~tail then false else if directory_stop - directory_start = 17 then true
    else if directory_stop - directory_start >= 18 then lit_step(arguments_view, directory_stop - 17, directory_stop - 18, "/") >= 0 else false): bool
  val root_stop = (if directory_stop - directory_start >= 17 then (if rooted then directory_stop - 17 else directory_start) else directory_start): [r:nat | directory_start <= r; r <= directory_stop] int r
  var head_dir : $B.builder(0) = $B.create()
  val () = put_range(arguments_view, head_start, head_stop, head_dir)
  val () = $B.bput(head_dir, "/")
  val () = put_range(arguments_view, directory_start, root_stop, head_dir)
  val @(head_array, head_len) = $B.to_arr(head_dir)
  val @(head_fz, head_bv) = $A.freeze<byte>(head_array)
  var list_path : $B.builder(0) = $B.create()
  val () = put_range(arguments_view, head_start, head_stop, list_path)
  val () = $B.bput(list_path, "/")
  val () = put_range(arguments_view, directory_start, directory_stop, list_path)
  val @(list_array, list_len) = $B.to_arr(list_path)
  val @(list_fz, list_bv) = $A.freeze<byte>(list_array)
  var changes : $B.builder(0) = $B.create()
  val not_listed = _list_if(rooted, list_bv, list_len, changes)
  val @(changes_arr, changes_len) = $B.to_arr(changes)
  val @(changes_fz, changes_bv) = $A.freeze<byte>(changes_arr)
  val failures =
    (if ~succ_whole then let
       val () = println! ("::error title=pin audit::tools/pin-audit/templates/successors.txt could not be read whole, so no file is refreshed: ", succ_why)
     in 1 end
     else if _successor_names_bad(succ_bv, succ_len, 0) > 0 then 1
     else if head_len >= 400 then let
       val () = println! ("::error title=pin audit::the head directory's name is longer than the 399 bytes the refresh will put in a path")
     in 1 end
     else if ~rooted then let
       val () = print! ("== refresh ")
       val () = print_range(arguments_view, repository_start, repository_stop)
       val () = println! (": the workflows directory is not a .github/workflows, nothing is refreshed")
     in 0 end
     else let
       val @(rewritten, unchanged, left, failed) = _refresh_lines(head_bv, head_len, changes_bv, changes_len, 0, succ_bv, succ_len, @(0, 0, 0, 0))
       val () = print! ("== refresh ")
       val () = print_range(arguments_view, repository_start, repository_stop)
       val () = println! (": ", rewritten + unchanged + left + failed, " files: ", rewritten, " rewritten, ", unchanged, " unchanged, ", left, " left alone, ", failed + not_listed, " failed")
     in failed + not_listed end): int
  val () = $A.drop<byte>(changes_fz, changes_bv)
  val () = $A.free<byte>($A.thaw<byte>(changes_fz))
  val () = $A.drop<byte>(list_fz, list_bv)
  val () = $A.free<byte>($A.thaw<byte>(list_fz))
  val () = $A.drop<byte>(head_fz, head_bv)
  val () = $A.free<byte>($A.thaw<byte>(head_fz))
  val () = $A.drop<byte>(succ_fz, succ_bv)
  val () = $A.free<byte>($A.thaw<byte>(succ_fz))
in if failures > 0 then 1 else 0 end

(* ============================================================
   The command line
   ============================================================ *)

(* The arguments args[0, args_len) from at (the program is argument 0): whether they are the options
   `--repository <name>` and `--file-tickets`, each at most once, in either order, with where the name is
   (repository_start = repository_stop when there is none) and whether tickets are asked for *)
fun _scan_arguments {l:agz}{n:pos}{args_len:nat | args_len <= n}{at:nat | at <= args_len}{named_start,named_stop:nat | named_start <= named_stop; named_stop <= args_len} .<args_len - at>.
  (args: !$A.borrow(byte, l, n), args_len: int args_len, at: int at, named: bool, named_start: int named_start, named_stop: int named_stop, tickets: bool)
  : [repository_start,repository_stop:nat | repository_start <= repository_stop; repository_stop <= args_len] @(bool, bool, int repository_start, int repository_stop, bool) =
  if at >= args_len then @(true, named, named_start, named_stop, tickets)
  else let
    val stop = find_byte(args, args_len, at, 0)
  in
    if line_is(args, at, stop, "--file-tickets") then
      (if tickets then @(false, named, named_start, named_stop, tickets)
       else if stop >= args_len then @(true, named, named_start, named_stop, true)
       else _scan_arguments(args, args_len, stop + 1, named, named_start, named_stop, true))
    else if line_is(args, at, stop, "--repository") then
      (if named then @(false, named, named_start, named_stop, tickets)
       else if stop >= args_len then @(false, named, named_start, named_stop, tickets)
       else let
         val value_start = stop + 1
         val value_stop = find_byte(args, args_len, value_start, 0)
       in
         if value_start >= args_len then @(false, named, named_start, named_stop, tickets)
         else if value_stop >= args_len then @(true, true, value_start, value_stop, tickets)
         else _scan_arguments(args, args_len, value_stop + 1, true, value_start, value_stop, tickets)
       end)
    else @(false, named, named_start, named_stop, tickets)
  end

(* The first place of args[0, args_len) after the program's own name *)
fn _after_program {l:agz}{n:pos}{args_len:nat | args_len <= n}
  (args: !$A.borrow(byte, l, n), args_len: int args_len): [after:nat | after <= args_len] int after = let
  val stop = find_byte(args, args_len, 0, 0)
in if stop >= args_len then args_len else stop + 1 end

(* ============================================================
   The run
   ============================================================ *)

(* Whether the variable GH_TOKEN is set to something: the workflow sets it from the secret AUDIT_TOKEN *)
fn _token_present (): bool = let
  var variable : $B.builder(0) = $B.create()
  val () = $B.bput(variable, "GH_TOKEN")
  val @(variable_array, variable_len) = $B.to_arr(variable)
  val value = $A.alloc<byte>(16)
  val present = (case+ $E.get_cstr(variable_array, 524288, value, 16) of | ~$R.some(k) => k > 0 | ~$R.none() => false): bool
  val () = $A.free<byte>(value)
  val () = $A.free<byte>(variable_array)
in present end

(* The commit of the checkout the audit runs in (git rev-parse HEAD): its 40 digits in the builder's array, else the array is empty and false *)
fn _checkout_commit (out: !$B.builder(0) >> $B.builder_v): bool = let
  val ended = run_into("git", args2(arg_text("rev-parse"), arg_text("HEAD")), out)
in
  case+ ended of
  | Read_whole() => true
  | Read_too_long() => false
  | Read_failed() => false
end

(* The audit itself: the allowlist and the templates read, the names of the repositories (the one named, else
   gh's list of the organisation) audited; commit_view is the commit of this checkout (empty without tickets) *)
fn _run_audit {arguments_loc,commit_loc:agz}{arguments_len,named_start,named_stop:nat | named_start <= named_stop; named_stop <= arguments_len; arguments_len <= 4096}
  (arguments_view: !$A.borrow(byte, arguments_loc, 4096), arguments_len: int arguments_len, named: bool, named_start: int named_start, named_stop: int named_stop,
   tickets: bool, commit_view: !$A.borrow(byte, commit_loc, 524288)): int = let
  var allow : $B.builder(0) = $B.create()
  val @(allow_end, allow_why) = read_constant("tools/pin-audit/allowlist.txt", allow)
  val @(allow_arr, allow_len) = $B.to_arr(allow)
  val @(allow_fz, allow_bv) = $A.freeze<byte>(allow_arr)
  val @(entries, bad_entries) =
    (case+ allow_end of
     | Read_whole() => allowlist_validate(allow_bv, allow_len)
     | Read_too_long() => let
         val () = println! ("::error title=pin audit::the allowlist tools/pin-audit/allowlist.txt is longer than the 524288 bytes the audit reads")
       in @(0, 1) end
     | Read_failed() => let
         val () = println! ("::error title=pin audit::the allowlist tools/pin-audit/allowlist.txt could not be read: ", allow_why)
       in @(0, 1) end): @(int, int)
  val allow_usable = (case+ allow_end of | Read_whole() => true | Read_too_long() => false | Read_failed() => false): bool
  var skip_list : $B.builder(0) = $B.create()
  val @(skip_end, skip_why) = read_constant("tools/pin-audit/skipped.txt", skip_list)
  val @(skip_arr, skip_len) = $B.to_arr(skip_list)
  val @(skip_fz, skip_bv) = $A.freeze<byte>(skip_arr)
  val @(skip_entries, bad_skip_entries) =
    (case+ skip_end of
     | Read_whole() => skiplist_validate(skip_bv, skip_len)
     | Read_too_long() => let
         val () = println! ("::error title=pin audit::the skip list tools/pin-audit/skipped.txt is longer than the 524288 bytes the audit reads")
       in @(0, 1) end
     | Read_failed() => let
         val () = println! ("::error title=pin audit::the skip list tools/pin-audit/skipped.txt could not be read: ", skip_why)
       in @(0, 1) end): @(int, int)
  val skip_usable = (case+ skip_end of | Read_whole() => true | Read_too_long() => false | Read_failed() => false): bool
  val @(templates, bad_templates) = _templates_check()
  val @(names_arr, names_len, names_listed) =
    (if named then let
       var one : $B.builder(0) = $B.create()
       val () = put_range(arguments_view, named_start, named_stop, one)
       val () = $B.bput(one, "\n")
       val @(one_array, one_len) = $B.to_arr(one)
     in @(one_array, one_len, true) end
     else let
       var names : $B.builder(0) = $B.create()
       val listed = run_into("gh", _list_argv(), names)
       val @(listed_array, listed_len) = $B.to_arr(names)
       val listed_whole =
         (case+ listed of
          | Read_whole() => true
          | Read_too_long() => let
              val () = println! ("::error title=pin audit::the list of the organisation's repositories is longer than the 524288 bytes the audit reads, so it would see part of it")
            in false end
          | Read_failed() => let
              val () = println! ("::error title=pin audit::the organisation's repositories could not be listed")
            in false end): bool
     in @(listed_array, listed_len, listed_whole) end): [names_loc:agz][names_len:nat | names_len <= 524288] @($A.arr(byte, names_loc, 524288), int names_len, bool)
  val @(names_fz, names_bv) = $A.freeze<byte>(names_arr)
  val result =
    (if names_listed && allow_usable && skip_usable then _audit_all(names_bv, names_len, allow_bv, allow_len, skip_bv, skip_len, tickets, commit_view, entries, bad_entries, skip_entries, bad_skip_entries, templates, bad_templates)
     else 1): int
  val () = $A.drop<byte>(names_fz, names_bv)
  val () = $A.free<byte>($A.thaw<byte>(names_fz))
  val () = $A.drop<byte>(skip_fz, skip_bv)
  val () = $A.free<byte>($A.thaw<byte>(skip_fz))
  val () = $A.drop<byte>(allow_fz, allow_bv)
  val () = $A.free<byte>($A.thaw<byte>(allow_fz))
in result end

#pub fn pin_audit_run (): int

(* The status of the audit: 0 when every workflow file of every repository
   passes and the allowlist and the templates are whole, else 1; 2 for arguments that are not
   `[--repository <name>] [--file-tickets]` *)
implement pin_audit_run () = let
  val arguments = $A.alloc<byte>(4096)
  val arguments_len = (case+ $E.args_read(arguments, 4096) of | ~$R.some(count) => count | ~$R.none() => 0): [count:nat | count <= 4096] int count
  val @(arguments_frozen, arguments_view) = $A.freeze<byte>(arguments)
  val first = _after_program(arguments_view, arguments_len)
  val @(arguments_ok, named, named_start, named_stop, tickets) = _scan_arguments(arguments_view, arguments_len, first, false, 0, 0, false)
  val first_stop = find_byte(arguments_view, arguments_len, first, 0)
  val result =
    (if line_is(arguments_view, first, first_stop, "--check") then let
       val @(check_ok, repository_start, repository_stop, head_start, head_stop, changes_start, changes_stop) = _check_arguments(arguments_view, arguments_len, first, "--check")
     in
       if check_ok then _run_check(arguments_view, arguments_len, repository_start, repository_stop, head_start, head_stop, changes_start, changes_stop)
       else let
         val () = println! ("usage: pin_audit --check <repository> <head directory> <changes file>")
       in 2 end
     end
     else if line_is(arguments_view, first, first_stop, "--refresh") then let
       val @(refresh_ok, repository_start, repository_stop, head_start, head_stop, directory_start, directory_stop) = _check_arguments(arguments_view, arguments_len, first, "--refresh")
     in
       if refresh_ok then _run_refresh(arguments_view, arguments_len, repository_start, repository_stop, head_start, head_stop, directory_start, directory_stop)
       else let
         val () = println! ("usage: pin_audit --refresh <repository> <head directory> <workflows directory>")
       in 2 end
     end
     else if ~arguments_ok then let
       val () = println! ("usage: pin_audit [--repository <name>] [--file-tickets] | pin_audit --check <repository> <head directory> <changes file>")
     in 2 end
     else if tickets && ~_token_present() then let
       val () = println! ("::error title=pin audit::AUDIT_TOKEN is missing: GH_TOKEN is empty, and the tickets are filed with it; nothing was filed")
     in 1 end
     else let
       val @(commit_array, commit_len, commit_known) =
         (if tickets then let
            var commit : $B.builder(0) = $B.create()
            val known = _checkout_commit(commit)
            val @(taken_array, taken_len) = $B.to_arr(commit)
          in @(taken_array, taken_len, known) end
          else let
            var commit : $B.builder(0) = $B.create()
            val @(taken_array, taken_len) = $B.to_arr(commit)
          in @(taken_array, taken_len, true) end): [commit_loc:agz][commit_len:nat | commit_len <= 524288] @($A.arr(byte, commit_loc, 524288), int commit_len, bool)
       val @(commit_frozen, commit_view) = $A.freeze<byte>(commit_array)
       val commit_ok = (if tickets then hex_step(commit_view, commit_len, 0, 40) >= 0 else true): bool
       val status =
         (if ~(commit_known && commit_ok) then let
            val () = println! ("::error title=pin audit::the commit of this checkout could not be read (git rev-parse HEAD)")
          in 1 end
          else _run_audit(arguments_view, arguments_len, named, named_start, named_stop, tickets, commit_view)): int
       val () = $A.drop<byte>(commit_frozen, commit_view)
       val () = $A.free<byte>($A.thaw<byte>(commit_frozen))
     in status end): int
  val () = $A.drop<byte>(arguments_frozen, arguments_view)
  val () = $A.free<byte>($A.thaw<byte>(arguments_frozen))
in result end
