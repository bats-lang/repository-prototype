(* audit_tests -- the tests of pin-audit (bats-lang/repository-prototype#396),
   run by `bats test` in tools/pin-audit after `bats build`.

   Each case plants repositories with `git init` under
   build/pin-audit-tests/<case>/planted/<name>.git, a copy of the templates,
   an allowlist and a stand-in `gh` (the package's own gh_stand_in binary,
   copied as bin/gh), and runs the built dist/debug/pin_audit there with
   GIT_CONFIG_GLOBAL mapping https://github.com/bats-lang/ to the planted
   directory (url.<dir>.insteadOf) and PATH starting at the stand-in's
   directory. The audit's output and exit status are what is judged. A
   case's directory is kept when it fails (and when it passes: `bats clean`
   removes build/), and a failing case prints the audit's whole output.
   Keyword: pin-audit tests. *)

#include "share/atspre_staload.hats"

#use array as A
#use arith as AR
#use builder as B
#use env as E
#use file as F
#use list as L
#use process as P
#use result as R

staload "support.sats"
staload "template.sats"
staload "allowlist.sats"

(* ============================================================
   Commands
   ============================================================ *)

(* dir/planted/name.git *)
fn _repo_arg {dir_len,name_len:nat | dir_len < 200; name_len < 100} (dir: string dir_len, name: string name_len): $P.arg_entry = let
  var out : $B.builder(0) = $B.create()
  val () = $B.bput(out, dir)
  val () = $B.bput(out, "/planted/")
  val () = $B.bput(out, name)
  val () = $B.bput(out, ".git")
  val @(arr, k) = $B.to_arr(out)
in @(arr, k) end

(* ============================================================
   Files
   ============================================================ *)

(* dir/planted/name.git/rel *)
fn _repo_path {dir_len,name_len,rel_len,file_len:nat | dir_len < 200; name_len < 100; rel_len < 300; file_len < 300}
  (dir: string dir_len, name: string name_len, rel: string rel_len, file: string file_len): path_text = let
  var out : $B.builder(0) = $B.create()
  val () = $B.bput(out, dir)
  val () = $B.bput(out, "/planted/")
  val () = $B.bput(out, name)
  val () = $B.bput(out, ".git/")
  val () = $B.bput(out, rel)
  val () = $B.bput(out, file)
  val @(arr, k) = $B.to_arr(out)
in @(arr, k) end

fun _put_repeated {n:nat} .<n>. (rope: !$B.sized_rope, n: int n): void =
  if n <= 0 then ()
  else let
    val () = $B.sized_rope_put(rope, 97)
  in _put_repeated(rope, n - 1) end

(* ============================================================
   A case's directory
   ============================================================ *)

(* A fresh dir: a git repository with one commit (made with fixed names and dates, so its
   hash is the same on every run: the commit the audit puts in a ticket), the templates, the
   stand-in gh, an allowlist with no entry and an empty name list. The old one, if any, is
   removed first. *)
fn _fresh {dir_len:nat | dir_len < 200} (dir: string dir_len): void = let
  val _ = run_ok("rm", args3(arg_text("-rf"), arg_text("--"), arg_text(dir)))
  val _ = run_ok("mkdir", $L.list_vt_cons(arg_text("-p"), $L.list_vt_cons(arg_text("--"),
            args3(join_text2(dir, "/tools/pin-audit"), join_text2(dir, "/planted"), join_text2(dir, "/bin")))))
  val _ = run_ok("cp", args3(arg_text("-R"), arg_text("templates"), join_text2(dir, "/tools/pin-audit/templates")))
  val _ = run_ok("cp", args2(arg_text("dist/debug/gh_stand_in"), join_text2(dir, "/bin/gh")))
  val _ = run_ok("git", args3(arg_text("init"), arg_text("-q"), arg_text(dir)))
  val _ = run_ok("env", $L.list_vt_cons(arg_text("GIT_AUTHOR_DATE=2026-01-01T00:00:00+0000"),
            $L.list_vt_cons(arg_text("GIT_COMMITTER_DATE=2026-01-01T00:00:00+0000"),
            $L.list_vt_cons(arg_text("git"), $L.list_vt_cons(arg_text("-C"), $L.list_vt_cons(arg_text(dir),
            $L.list_vt_cons(arg_text("-c"), $L.list_vt_cons(arg_text("user.name=plant"),
            $L.list_vt_cons(arg_text("-c"), $L.list_vt_cons(arg_text("user.email=plant@example.com"),
            $L.list_vt_cons(arg_text("-c"), $L.list_vt_cons(arg_text("commit.gpgsign=false"),
            $L.list_vt_cons(arg_text("commit"), $L.list_vt_cons(arg_text("-q"), $L.list_vt_cons(arg_text("--allow-empty"),
            args2(arg_text("-m"), arg_text("plant")))))))))))))))))
  var allowlist : $B.sized_rope = $B.sized_rope_create()
  val () = $B.sized_rope_bput(allowlist, "# no entries\n")
  val _ = write_rope(join_path3(dir, "/", "tools/pin-audit/allowlist.txt"), allowlist)
  var skip_list : $B.sized_rope = $B.sized_rope_create()
  val () = $B.sized_rope_bput(skip_list, "# no entries\n")
  val _ = write_rope(join_path3(dir, "/", "tools/pin-audit/skipped.txt"), skip_list)
  var required : $B.sized_rope = $B.sized_rope_create()
  val () = $B.sized_rope_bput(required, "# no entries\n")
  val _ = write_rope(join_path3(dir, "/", "tools/pin-audit/required.txt"), required)
  var names : $B.sized_rope = $B.sized_rope_create()
  val _ = write_rope(join_path3(dir, "/", "gh-names.txt"), names)
in () end

(* The list of the required workflow files of the case, as written *)
fn _required_raw {dir_len,content_len:nat | dir_len < 200; content_len < 100000} (dir: string dir_len, content: string content_len): void = let
  var text : $B.sized_rope = $B.sized_rope_create()
  val () = $B.sized_rope_bput(text, content)
  val _ = write_rope(join_path3(dir, "/", "tools/pin-audit/required.txt"), text)
in () end

(* The skip list of the case, as written *)
fn _skip_raw {dir_len,content_len:nat | dir_len < 200; content_len < 100000} (dir: string dir_len, content: string content_len): void = let
  var text : $B.sized_rope = $B.sized_rope_create()
  val () = $B.sized_rope_bput(text, content)
  val _ = write_rope(join_path3(dir, "/", "tools/pin-audit/skipped.txt"), text)
in () end

(* The repository dir/planted/name.git, a new one, with no commit *)
fn _plant {dir_len,name_len:nat | dir_len < 200; name_len < 100} (dir: string dir_len, name: string name_len): void = let
  val _ = run_ok("git", args3(arg_text("init"), arg_text("-q"), _repo_arg(dir, name)))
in () end

(* The repository's commit of everything written in it *)
fn _commit {dir_len,name_len:nat | dir_len < 200; name_len < 100} (dir: string dir_len, name: string name_len): void = let
  val _ = run_ok("git", args4(arg_text("-C"), _repo_arg(dir, name), arg_text("add"), arg_text("-A")))
  val _ = run_ok("git", $L.list_vt_cons(arg_text("-C"), $L.list_vt_cons(_repo_arg(dir, name),
            $L.list_vt_cons(arg_text("-c"), $L.list_vt_cons(arg_text("user.name=plant"),
            $L.list_vt_cons(arg_text("-c"), $L.list_vt_cons(arg_text("user.email=plant@example.com"),
            args4(arg_text("commit"), arg_text("-q"), arg_text("-m"), arg_text("plant")))))))))
in () end

(* The rope as a file of the planted repository, in folder rel (a
   directory is made) *)
fn _put_rope {dir_len,name_len,rel_len,file_len:nat | dir_len < 200; name_len < 100; rel_len < 300; file_len < 300}
  (dir: string dir_len, name: string name_len, rel: string rel_len, file: string file_len, text: $B.sized_rope): void = let
  val _ = run_ok("mkdir", args3(arg_text("-p"), arg_text("--"), join_text2(dir, "/planted/")))
  var folder : $B.builder(0) = $B.create()
  val () = $B.bput(folder, dir)
  val () = $B.bput(folder, "/planted/")
  val () = $B.bput(folder, name)
  val () = $B.bput(folder, ".git/")
  val () = $B.bput(folder, rel)
  val @(folder_array, folder_len) = $B.to_arr(folder)
  val _ = run_ok("mkdir", args3(arg_text("-p"), arg_text("--"), @(folder_array, folder_len)))
  val _ = write_rope(_repo_path(dir, name, rel, file), text)
in () end

(* The text of a file of the planted repository *)
fn _put {dir_len,name_len,rel_len,file_len,content_len:nat | dir_len < 200; name_len < 100; rel_len < 300; file_len < 300; content_len < 100000}
  (dir: string dir_len, name: string name_len, rel: string rel_len, file: string file_len, content: string content_len): void = let
  var text : $B.sized_rope = $B.sized_rope_create()
  val () = $B.sized_rope_bput(text, content)
in _put_rope(dir, name, rel, file, text) end

(* A workflow file of the planted repository *)
fn _workflow {dir_len,name_len,file_len,content_len:nat | dir_len < 200; name_len < 100; file_len < 300; content_len < 100000}
  (dir: string dir_len, name: string name_len, file: string file_len, content: string content_len): void =
  _put(dir, name, ".github/workflows/", file, content)

(* mutate = ~2 fills each hole with a value of its own, by its order k from 0: a commit that ends in the hex digit k mod 16, a comment
   that ends in the digit k mod 10 after a space (the minute is the given one), so that no two holes of one kind hold the same value *)
fun _fill_loop {l:agz}{template_len:nat | template_len <= 524288}{template_at:nat | template_at <= template_len}{commit_len,comment_len,minute_len:nat} .<template_len - template_at>.
  (template_text: !$A.borrow(byte, l, 524288), template_len: int template_len, template_at: int template_at, out: !$B.sized_rope,
   commit: string commit_len, comment: string comment_len, minute: string minute_len, mutate: int, k: int): void = let
  val commit_end = lit_step(template_text, template_len, template_at, "@@COMMIT@@")
in
  if commit_end >= 0 then let
    val () =
      if mutate = ~2 then let
        val () = $B.sized_rope_bput(out, "0123456789abcdef0123456789abcdef0123456")
      in $B.sized_rope_put(out, $AR.low_byte(if k mod 16 < 10 then 48 + k mod 16 else 87 + k mod 16)) end
      else $B.sized_rope_bput(out, commit)
  in _fill_loop(template_text, template_len, commit_end, out, commit, comment, minute, mutate, k + 1) end
  else let
    val comment_end = lit_step(template_text, template_len, template_at, "@@COMMENT@@")
  in
    if comment_end >= 0 then let
      val () = $B.sized_rope_bput(out, comment)
      val () =
        if mutate = ~2 then let
          val () = $B.sized_rope_put(out, $AR.low_byte(32))
        in $B.sized_rope_put(out, $AR.low_byte(48 + k mod 10)) end
        else ()
    in _fill_loop(template_text, template_len, comment_end, out, commit, comment, minute, mutate, k + 1) end
    else let
      val minute_end = lit_step(template_text, template_len, template_at, "@@MINUTE@@")
    in
      if minute_end >= 0 then let
        val () = $B.sized_rope_bput(out, minute)
      in _fill_loop(template_text, template_len, minute_end, out, commit, comment, minute, mutate, k + 1) end
      else if template_at >= template_len then ()
      else let
        val byte_value = byte2int0($A.read<byte>(template_text, template_at))
        val () = $B.sized_rope_put(out, $AR.low_byte(if template_at = mutate then 126 else byte_value))
      in _fill_loop(template_text, template_len, template_at + 1, out, commit, comment, minute, mutate, k) end
    end
  end
end

(* The template at template_path with its holes filled with the values
   (mutate: the place of one byte of a segment changed to `~`, or ~1), as
   a workflow file of the planted repository *)
fn _fill {dir_len,name_len,file_len,template_path_len,commit_len,comment_len,minute_len:nat | dir_len < 200; name_len < 100; file_len < 300; template_path_len < 4096}
  (dir: string dir_len, name: string name_len, file: string file_len, template_path: string template_path_len,
   commit: string commit_len, comment: string comment_len, minute: string minute_len, mutate: int): void = let
  var template : $B.builder(0) = $B.create()
  val @(ended, _) = read_constant(template_path, template)
  val @(template_array, template_len) = $B.to_arr(template)
  val @(template_frozen, template_view) = $A.freeze<byte>(template_array)
  var text : $B.sized_rope = $B.sized_rope_create()
  val () = _fill_loop(template_view, template_len, 0, text, commit, comment, minute, mutate, 0)
  val () = $A.drop<byte>(template_frozen, template_view)
  val () = $A.free<byte>($A.thaw<byte>(template_frozen))
in _put_rope(dir, name, ".github/workflows/", file, text) end

(* The sha256 of the text, as 64 digits, appended to the rope *)
fn _hash_into {content_len:nat | content_len < 100000} (text: !$B.sized_rope, content: string content_len): void = let
  var body : $B.builder(0) = $B.create()
  val () = $B.bput(body, content)
  val @(arr, k) = $B.to_arr(body)
  val hex = sha256_hex(arr, k)
  val () = $A.free<byte>(arr)
  val @(hash_frozen, hash_view) = $A.freeze<byte>(hex)
  val () = $B.sized_rope_copy(text, hash_view, 0, 64)
  val () = $A.drop<byte>(hash_frozen, hash_view)
  val () = $A.free<byte>($A.thaw<byte>(hash_frozen))
in () end

(* The allowlist of the case: one entry, the key, the sha256 of the first
   content, the sha256 of the second when it is not empty, and ` # ` and
   the comment when it is not empty *)
fn _allow {dir_len,key_len,first_len,second_len,comment_len:nat | dir_len < 200; key_len < 1000; first_len < 100000; second_len < 100000; comment_len < 1000}
  (dir: string dir_len, key: string key_len, first: string first_len, second: string second_len, comment: string comment_len): void = let
  var text : $B.sized_rope = $B.sized_rope_create()
  val () = $B.sized_rope_bput(text, key)
  val () = $B.sized_rope_bput(text, " ")
  val () = _hash_into(text, first)
  val () =
    if text_length(second) > 0 then let
      val () = $B.sized_rope_bput(text, " ")
    in _hash_into(text, second) end
    else ()
  val () =
    if text_length(comment) > 0 then let
      val () = $B.sized_rope_bput(text, " # ")
    in $B.sized_rope_bput(text, comment) end
    else ()
  val () = $B.sized_rope_bput(text, "\n")
  val _ = write_rope(join_path3(dir, "/", "tools/pin-audit/allowlist.txt"), text)
in () end

(* The allowlist of the case, as written *)
fn _allow_raw {dir_len,content_len:nat | dir_len < 200; content_len < 100000} (dir: string dir_len, content: string content_len): void = let
  var text : $B.sized_rope = $B.sized_rope_create()
  val () = $B.sized_rope_bput(text, content)
  val _ = write_rope(join_path3(dir, "/", "tools/pin-audit/allowlist.txt"), text)
in () end

(* The names gh prints, one on each line *)
fn _names {dir_len,content_len:nat | dir_len < 200; content_len < 100000} (dir: string dir_len, content: string content_len): void = let
  var text : $B.sized_rope = $B.sized_rope_create()
  val () = $B.sized_rope_bput(text, content)
  val _ = write_rope(join_path3(dir, "/", "gh-names.txt"), text)
in () end

(* A file of the case (an empty one: gh-fail makes the stand-in exit 1,
   gh-flood makes it print more than the audit reads) *)
fn _flag {dir_len,file_len:nat | dir_len < 200; file_len < 300} (dir: string dir_len, file: string file_len): void = let
  var text : $B.sized_rope = $B.sized_rope_create()
  val _ = write_rope(join_path3(dir, "/", file), text)
in () end

(* gitconfig of the case: https://github.com/bats-lang/ is the directory of
   its planted repositories (url.<dir>.insteadOf) *)
fn _config {dir_len:nat | dir_len < 200} (dir: string dir_len): void = let
  val cwd = $A.alloc<byte>(4096)
  val cwd_len = cwd_length(cwd)
  val @(cwd_frozen, cwd_view) = $A.freeze<byte>(cwd)
  var text : $B.sized_rope = $B.sized_rope_create()
  val () = $B.sized_rope_bput(text, "[url \"file://")
  val () = $B.sized_rope_copy(text, cwd_view, 0, cwd_len)
  val () = $B.sized_rope_bput(text, "/")
  val () = $B.sized_rope_bput(text, dir)
  val () = $B.sized_rope_bput(text, "/planted/\"]\n\tinsteadOf = https://github.com/bats-lang/\n")
  val _ = write_rope(join_path3(dir, "/", "gitconfig"), text)
  val () = $A.drop<byte>(cwd_frozen, cwd_view)
  val () = $A.free<byte>($A.thaw<byte>(cwd_frozen))
in () end

(* ============================================================
   Running the audit
   ============================================================ *)

(* The built audit in dir with the options (its arguments), with the stand-in gh first on PATH, the
   planted repositories behind GIT_CONFIG_GLOBAL and the entry token (GH_TOKEN=<value>, empty for
   no token) in its environment: its exit status, its output in out *)
fn _audit_run {dir_len,token_len:nat | dir_len < 200; token_len < 200}
  (dir: string dir_len, options: $L.listv($P.arg_entry), token: string token_len, out: !$B.builder(0) >> $B.builder_v): @(int, read_end) = let
  val () = _config(dir)
  val cwd = $A.alloc<byte>(4096)
  val cwd_len = cwd_length(cwd)
  val @(cwd_frozen, cwd_view) = $A.freeze<byte>(cwd)
  var pname : $B.builder(0) = $B.create()
  val () = $B.bput(pname, "PATH")
  val @(variable_array, _) = $B.to_arr(pname)
  val old = $A.alloc<byte>(8192)
  val old_path_len = (case+ $E.get_cstr(variable_array, 524288, old, 8192) of | ~$R.some(k) => k | ~$R.none() => 0): [k:nat | k <= 8192] int k
  val () = $A.free<byte>(variable_array)
  val @(old_frozen, old_view) = $A.freeze<byte>(old)
  var path_entry : $B.builder(0) = $B.create()
  val () = $B.bput(path_entry, "PATH=")
  val () = put_range(cwd_view, 0, cwd_len, path_entry)
  val () = $B.bput(path_entry, "/")
  val () = $B.bput(path_entry, dir)
  val () = $B.bput(path_entry, "/bin:")
  val () = put_range(old_view, 0, old_path_len, path_entry)
  val @(path_entry_array, path_entry_len) = $B.to_arr(path_entry)
  var config_entry : $B.builder(0) = $B.create()
  val () = $B.bput(config_entry, "GIT_CONFIG_GLOBAL=")
  val () = put_range(cwd_view, 0, cwd_len, config_entry)
  val () = $B.bput(config_entry, "/")
  val () = $B.bput(config_entry, dir)
  val () = $B.bput(config_entry, "/gitconfig")
  val @(config_entry_array, config_entry_len) = $B.to_arr(config_entry)
  var directory : $B.builder(0) = $B.create()
  val () = $B.bput(directory, dir)
  val result = run_keeping_in(directory, "env",
    $L.list_vt_cons(arg_text(token), $L.list_vt_cons(@(path_entry_array, path_entry_len), $L.list_vt_cons(@(config_entry_array, config_entry_len),
      $L.list_vt_cons(arg_text("../../../dist/debug/pin_audit"), options)))), out)
  val () = $A.drop<byte>(old_frozen, old_view)
  val () = $A.free<byte>($A.thaw<byte>(old_frozen))
  val () = $A.drop<byte>(cwd_frozen, cwd_view)
  val () = $A.free<byte>($A.thaw<byte>(cwd_frozen))
in result end

(* The audit with no option and no token *)
fn _audit {dir_len:nat | dir_len < 200} (dir: string dir_len, out: !$B.builder(0) >> $B.builder_v): @(int, read_end) =
  _audit_run(dir, no_arguments(), "GH_TOKEN=", out)

(* Runs the case with the options and the token and judges it: the exit status is want, the output holds
   the three texts and lacks the last. A failing case prints what it saw. *)
fn _judge_run {dir_len,token_len,first_len,second_len,third_len,absent_len:nat | dir_len < 200; token_len < 200}
  (dir: string dir_len, options: $L.listv($P.arg_entry), token: string token_len,
   want: int, first: string first_len, second: string second_len, third: string third_len, absent: string absent_len): bool = let
  var out : $B.builder(0) = $B.create()
  val @(status, ended) = _audit_run(dir, options, token, out)
  val @(output_array, output_len) = $B.to_arr(out)
  val @(output_frozen, output_view) = $A.freeze<byte>(output_array)
  val whole = (case+ ended of | Read_whole() => true | Read_too_long() => false | Read_failed() => false): bool
  val good = whole && status = want && output_has(output_view, output_len, first) && output_has(output_view, output_len, second) && output_has(output_view, output_len, third) && output_lacks(output_view, output_len, absent): bool
  val () =
    if good then ()
    else let
      val () = println! ("FAIL ", dir, ": exit status ", status, " (wanted ", want, "), the output was read whole: ", whole)
      val () = println! ("  wanted: ", first, " | ", second, " | ", third, " | and lacking: ", absent)
      val () = println! ("  the audit's output:")
      val () = print_range(output_view, 0, output_len)
    in println! ("  (the case's directory ", dir, " is kept)") end
  val () = $A.drop<byte>(output_frozen, output_view)
  val () = $A.free<byte>($A.thaw<byte>(output_frozen))
in good end

(* ... with no option and no token *)
fn _judge {dir_len,first_len,second_len,third_len,absent_len:nat | dir_len < 200}
  (dir: string dir_len, want: int, first: string first_len, second: string second_len, third: string third_len, absent: string absent_len): bool =
  _judge_run(dir, no_arguments(), "GH_TOKEN=", want, first, second, third, absent)

(* The file file of the case's directory read into out *)
fn _read_file_of {dir_len,file_len:nat | dir_len < 200; file_len < 200}
  (dir: string dir_len, file: string file_len, out: !$B.builder(0) >> $B.builder_v): @(read_end, string) = let
  val @(path_array, path_len) = join_path3(dir, "/", file)
  val @(path_frozen, path_view) = $A.freeze<byte>(path_array)
  val read = read_file(path_view, path_len, out)
  val () = $A.drop<byte>(path_frozen, path_view)
  val () = $A.free<byte>($A.thaw<byte>(path_frozen))
in read end

(* Whether the file of the case's directory holds the first text and lacks the second (a file that is not there is empty) *)
fn _file_judge {dir_len,file_len,has_len,lacks_len:nat | dir_len < 200; file_len < 200}
  (dir: string dir_len, file: string file_len, has: string has_len, lacks: string lacks_len): bool = let
  var text : $B.builder(0) = $B.create()
  val @(ended, _) = _read_file_of(dir, file, text)
  val @(text_array, text_len) = $B.to_arr(text)
  val @(text_frozen, text_view) = $A.freeze<byte>(text_array)
  val read_ok = (case+ ended of | Read_whole() => true | Read_too_long() => false | Read_failed() => text_length(has) = 0): bool
  val good = read_ok && output_has(text_view, text_len, has) && output_lacks(text_view, text_len, lacks)
  val () =
    if good then ()
    else let
      val () = println! ("FAIL ", dir, "/", file, ": wanted it to hold: ", has, " | and lack: ", lacks)
      val () = println! ("  it was:")
    in print_range(text_view, 0, text_len) end
  val () = $A.drop<byte>(text_frozen, text_view)
  val () = $A.free<byte>($A.thaw<byte>(text_frozen))
in good end

(* The line `<sha256 of templates/<name>> <name>` appended to out when the entry name_view[0, name_len) ends in .yml:
   0, or 1 when it could not be (said) *)
fn _template_hash_line {m:nat | m <= 524288}{l:agz}{k:nat | k <= 1024}
  (out: !$B.builder(m) >> $B.builder_v, name_view: !$A.borrow(byte, l, 1024), name_len: int k): int = let
  val yml = (if name_len >= 5 then lit_step(name_view, name_len, name_len - 4, ".yml") >= 0 else false): bool
in
  if ~yml then 0
  else if $B.length(out) + 66 + name_len > 524288 then let
    val () = println! ("FAIL the hashes of the templates are more than 524288 bytes")
  in 1 end
  else let
    var path : $B.builder(0) = $B.create()
    val () = $B.bput(path, "templates/")
    val () = put_range(name_view, 0, name_len, path)
    val @(path_array, path_len) = $B.to_arr(path)
    val @(path_frozen, path_view) = $A.freeze<byte>(path_array)
    var content : $B.builder(0) = $B.create()
    val @(ended, why) = read_file(path_view, path_len, content)
    val () = $A.drop<byte>(path_frozen, path_view)
    val () = $A.free<byte>($A.thaw<byte>(path_frozen))
    val @(content_array, content_len) = $B.to_arr(content)
    val hex = sha256_hex(content_array, content_len)
    val () = $A.free<byte>(content_array)
    val @(hex_frozen, hex_view) = $A.freeze<byte>(hex)
    val () = put_range(hex_view, 0, 64, out)
    val () = $B.bput(out, " ")
    val () = put_range(name_view, 0, name_len, out)
    val () = $B.put_newline(out)
    val () = $A.drop<byte>(hex_frozen, hex_view)
    val () = $A.free<byte>($A.thaw<byte>(hex_frozen))
  in
    case+ ended of
    | Read_whole() => 0
    | Read_too_long() => let val () = println! ("FAIL a template is longer than 524288 bytes") in 1 end
    | Read_failed() => let val () = println! ("FAIL a template could not be read: ", why) in 1 end
  end
end

(* The hash lines of entry i and after of the templates directory appended to out: how many could not be *)
fun _template_hash_lines {n:nat}{i:nat | i <= n}{m:nat | m <= 524288} .<n - i>.
  (entries: !$F.entries(n), n: int n, i: int i, out: !$B.builder(m) >> $B.builder_v): int =
  if i >= n then 0
  else let
    val name_buffer = $A.alloc<byte>(1024)
    val name_len = $F.entries_name(entries, i, name_buffer, 1024)
    val @(name_frozen, name_view) = $A.freeze<byte>(name_buffer)
    val here = _template_hash_line(out, name_view, name_len)
    val () = $A.drop<byte>(name_frozen, name_view)
    val () = $A.free<byte>($A.thaw<byte>(name_frozen))
  in here + _template_hash_lines(entries, n, i + 1, out) end

(* How many lines of text[0, k) from q begin with the 64 digits of the line text[p, p_end): each pair is said *)
fun _same_after {l:agz}{n:pos}{k:nat | k <= n}{p,p_end:nat | p + 64 <= p_end; p_end <= k}{q:nat | q <= k} .<k - q>.
  (text: !$A.borrow(byte, l, n), k: int k, p: int p, p_end: int p_end, q: int q): int =
  if q + 64 > k then 0
  else let
    val q_end = line_end(text, k, q)
    val here =
      (if q_end < q + 64 then 0
       else if range_eq_in(text, p, p + 64, q) then let
         val () = print! ("FAIL two templates are the same bytes:")
         val () = print_range(text, p + 64, p_end)
         val () = print! (" and")
         val () = print_range(text, q + 64, q_end)
       in (println! (); 1) end
       else 0): int
  in if q_end >= k then here else here + _same_after(text, k, p, p_end, q_end + 1) end

(* How many pairs of the hash lines of text[0, k) from p have the same digits *)
fun _same_lines {l:agz}{n:pos}{k:nat | k <= n}{p:nat | p <= k} .<k - p>.
  (text: !$A.borrow(byte, l, n), k: int k, p: int p): int =
  if p + 64 > k then 0
  else let
    val p_end = line_end(text, k, p)
  in
    if p_end >= k then 0
    else if p_end < p + 64 then _same_lines(text, k, p_end + 1)
    else _same_after(text, k, p, p_end, p_end + 1) + _same_lines(text, k, p_end + 1)
  end

(* How many pairs of templates are the same bytes, each said (#1143: the audit names the first equal template, so the
   second is never named); a templates directory that cannot be listed counts as one *)
fn _same_templates (): int = let
  var path : $B.builder(0) = $B.create()
  val () = $B.bput(path, "templates")
  val @(path_array, path_len) = $B.to_arr(path)
  val @(path_frozen, path_view) = $A.freeze<byte>(path_array)
  val listed = dir_entries(path_view, path_len)
  val () = $A.drop<byte>(path_frozen, path_view)
  val () = $A.free<byte>($A.thaw<byte>(path_frozen))
in
  case+ listed of
  | ~$R.err(failure) => let val () = println! ("FAIL templates could not be listed: ", $F.io_error_text(failure)) in 1 end
  | ~$R.ok(entries) => let
      var lines : $B.builder(0) = $B.create()
      val unread = _template_hash_lines(entries, $F.entries_count(entries), 0, lines)
      val () = $F.entries_free(entries)
      val @(lines_array, lines_len) = $B.to_arr(lines)
      val @(lines_frozen, lines_view) = $A.freeze<byte>(lines_array)
      val same = _same_lines(lines_view, lines_len, 0)
      val () = $A.drop<byte>(lines_frozen, lines_view)
      val () = $A.free<byte>($A.thaw<byte>(lines_frozen))
    in unread + same end
end

(* The text a ticket's body has for the file path (in backquotes) whose template is template_path, filled
   with the values: written to the rope. The test's own copy of the body's form, so the audit's is
   compared with a text that is not its code. *)
fn _expect_section {path_len,template_path_len,commit_len,comment_len,minute_len:nat | path_len < 100; template_path_len < 4096}
  (body: !$B.sized_rope, path: string path_len, template_path: string template_path_len,
   commit: string commit_len, comment: string comment_len, minute: string minute_len): void = let
  val () = $B.sized_rope_bput(body, "## `")
  val () = $B.sized_rope_bput(body, path)
  val () = $B.sized_rope_bput(body, "`\n\nThe audit compares bytes: the file is exactly this text.\n\n```\n")
  var template : $B.builder(0) = $B.create()
  val @(ended, _) = read_constant(template_path, template)
  val @(template_array, template_len) = $B.to_arr(template)
  val @(template_frozen, template_view) = $A.freeze<byte>(template_array)
  val () = _fill_loop(template_view, template_len, 0, body, commit, comment, minute, ~1, 0)
  val () = $A.drop<byte>(template_frozen, template_view)
  val () = $A.free<byte>($A.thaw<byte>(template_frozen))
in $B.sized_rope_bput(body, "```\n\n") end

(* The start of every ticket's body *)
fn _expect_start (body: !$B.sized_rope): void =
  $B.sized_rope_bput(body, "These files are neither listed by sha256 in tools/pin-audit/allowlist.txt of bats-lang/repository-prototype nor equal to a template there with its holes filled. The correct file is shown for each.\n\n")

(* The end of the body of the ticket of the repository repository *)
fn _expect_end {repository_len:nat | repository_len < 100} (body: !$B.sized_rope, repository: string repository_len): void = let
  val () = $B.sized_rope_bput(body, "Done when: `pin_audit --repository ")
  val () = $B.sized_rope_bput(body, repository)
in $B.sized_rope_bput(body, "` exits 0.\n") end

(* The path of the body the audit wrote for the repository, as an argument *)
fn _actual_body_arg {dir_len,repository_len:nat | dir_len < 100; repository_len < 100}
  (dir: string dir_len, repository: string repository_len): $P.arg_entry = let
  var actual_path : $B.builder(0) = $B.create()
  val () = $B.bput(actual_path, dir)
  val () = $B.bput(actual_path, "/audit-clones/")
  val () = $B.bput(actual_path, repository)
  val () = $B.bput(actual_path, ".ticket.md")
  val @(actual_array, actual_len) = $B.to_arr(actual_path)
in @(actual_array, actual_len) end

(* Whether the body the audit wrote for the repository (audit-clones/<repository>.ticket.md of the case's directory)
   is byte for byte the expected text; a difference is shown *)
fn _body_is {dir_len,repository_len:nat | dir_len < 100; repository_len < 100}
  (dir: string dir_len, repository: string repository_len, expected: $B.sized_rope): bool = let
  val _ = write_rope(join_path3(dir, "/", "expected-body.md"), expected)
  val same = run_ok("cmp", args3(arg_text("-s"), join_text2(dir, "/expected-body.md"), _actual_body_arg(dir, repository)))
  val () =
    if same then ()
    else let
      val () = println! ("FAIL ", dir, ": the ticket's body is not the expected text; diff expected actual:")
      var shown : $B.builder(0) = $B.create()
      val @(_, _) = run_keeping("diff", args2(join_text2(dir, "/expected-body.md"), _actual_body_arg(dir, repository)), shown)
      val @(shown_array, shown_len) = $B.to_arr(shown)
      val @(shown_frozen, shown_view) = $A.freeze<byte>(shown_array)
      val () = print_range(shown_view, 0, shown_len)
      val () = $A.drop<byte>(shown_frozen, shown_view)
      val () = $A.free<byte>($A.thaw<byte>(shown_frozen))
    in () end
in same end

(* ============================================================
   The templates' holes, in the matcher
   ============================================================ *)

(* Whether the file is the template, each as a text of its own *)
fn _matches {template_string_len,file_string_len:nat | template_string_len < 4096; file_string_len < 4096} (template: string template_string_len, file: string file_string_len): bool = let
  var template_builder : $B.builder(0) = $B.create()
  val () = $B.bput(template_builder, template)
  val @(template_array, template_len) = $B.to_arr(template_builder)
  var file_builder : $B.builder(0) = $B.create()
  val () = $B.bput(file_builder, file)
  val @(file_array, file_len) = $B.to_arr(file_builder)
  val @(template_frozen, template_view) = $A.freeze<byte>(template_array)
  val @(file_frozen, file_view) = $A.freeze<byte>(file_array)
  val result = template_matches(template_view, template_len, file_view, file_len)
  val () = $A.drop<byte>(file_frozen, file_view)
  val () = $A.free<byte>($A.thaw<byte>(file_frozen))
  val () = $A.drop<byte>(template_frozen, template_view)
  val () = $A.free<byte>($A.thaw<byte>(template_frozen))
in result end

$UNITTEST.run begin

(* The commit hole: exactly 40 lowercase hexadecimal digits *)
fn test_hole_commit_class (): bool =
  _matches("a@@COMMIT@@b", "a0123456789abcdef0123456789abcdef01234567b")
  && ~_matches("a@@COMMIT@@b", "a0123456789abcdef0123456789abcdef0123456b")
  && ~_matches("a@@COMMIT@@b", "a0123456789abcdef0123456789abcdef012345678b")
  && ~_matches("a@@COMMIT@@b", "a0123456789ABCDEF0123456789abcdef01234567b")
  && ~_matches("a@@COMMIT@@b", "a0123456789abcdef0123456789abcdef0123456gb")
  && ~_matches("a@@COMMIT@@b", "ab")

(* The comment hole: one or more printable ASCII characters, to the end of
   the line *)
fn test_hole_comment_class (): bool =
  _matches("x # @@COMMENT@@\n", "x # repository-prototype main 0123abc\n")
  && _matches("x # @@COMMENT@@\n", "x # a\n")
  && _matches("x # @@COMMENT@@\n", "x # ~ #!\"\n")
  && ~_matches("x # @@COMMENT@@\n", "x # \n")
  && ~_matches("x # @@COMMENT@@\n", "x # a\tb\n")
  && ~_matches("x # @@COMMENT@@\n", "x # a\r\n")
  && ~_matches("x # @@COMMENT@@\n", "x # a")
  && ~_matches("x # @@COMMENT@@\n", "x # a\nb\n")

(* The minute hole: one or two digits *)
fn test_hole_minute_class (): bool =
  _matches("'@@MINUTE@@ 5 * * *'", "'7 5 * * *'")
  && _matches("'@@MINUTE@@ 5 * * *'", "'17 5 * * *'")
  && _matches("'@@MINUTE@@ 5 * * *'", "'59 5 * * *'")
  && ~_matches("'@@MINUTE@@ 5 * * *'", "'123 5 * * *'")
  && ~_matches("'@@MINUTE@@ 5 * * *'", "' 5 * * *'")
  && ~_matches("'@@MINUTE@@ 5 * * *'", "'a 5 * * *'")
  && ~_matches("'@@MINUTE@@ 5 * * *'", "'-1 5 * * *'")

(* A segment is compared byte for byte, and the file ends where the
   template does *)
fn test_segments_are_exact (): bool =
  _matches("abc @@MINUTE@@ def\n", "abc 1 def\n")
  && ~_matches("abc @@MINUTE@@ def\n", "abd 1 def\n")
  && ~_matches("abc @@MINUTE@@ def\n", "abc 1 def")
  && ~_matches("abc @@MINUTE@@ def\n", "abc 1 def\n\n")
  && ~_matches("abc @@MINUTE@@ def\n", "abc 1 de\n")
  && ~_matches("abc @@MINUTE@@ def\n", "abc 1  def\n")
  && _matches("", "")
  && ~_matches("", "a")

end

(* ============================================================
   Planted repositories
   ============================================================ *)

$UNITTEST.run begin

(* Canonical callers pass: each template with its holes filled, the minute
   of one digit and of two; and no two templates are the same bytes (#1143) *)
fn test_canonical_callers_pass (): bool = let
  val dir = "build/pin-audit-tests/canonical"
  val () = _fresh(dir)
  val () = _plant(dir, "ok")
  val () = _fill(dir, "ok", "check.yml", "templates/check.yml", "0123456789abcdef0123456789abcdef01234567", "repository-prototype main 0123456", "17", ~1)
  val () = _fill(dir, "ok", "relock.yml", "templates/relock.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1)
  val () = _fill(dir, "ok", "publish.yml", "templates/publish.yml", "0123456789abcdef0123456789abcdef01234567", "x", "0", ~1)
  val () = _commit(dir, "ok")
  val () = _names(dir, "ok\n")
  val judged = _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check.yml",
                      ".github/workflows/relock.yml: pass, equal to the template relock.yml",
                      ".github/workflows/publish.yml: pass, equal to the template publish.yml", "::error")
in judged && _same_templates() = 0 end

(* A relock.yml equal to the regenerating caller's template (bats#538, repository-prototype#541) passes by that template's name *)
fn test_regenerating_relock_passes (): bool = let
  val dir = "build/pin-audit-tests/regenerate"
  val () = _fresh(dir)
  val () = _plant(dir, "compiler")
  val () = _fill(dir, "compiler", "relock.yml", "templates/relock-regenerate.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "41", ~1)
  val () = _commit(dir, "compiler")
  val () = _names(dir, "compiler\n")
in _judge(dir, 0, ".github/workflows/relock.yml: pass, equal to the template relock-regenerate.yml", "0 not canonical", "", "::error") end

(* A relock.yml equal to pwa's repin caller's template (repository-prototype#563) passes by that template's name *)
fn test_repinning_relock_passes (): bool = let
  val dir = "build/pin-audit-tests/repin"
  val () = _fresh(dir)
  val () = _plant(dir, "app")
  val () = _fill(dir, "app", "relock.yml", "templates/relock-repin.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "13", ~1)
  val () = _commit(dir, "app")
  val () = _names(dir, "app\n")
in _judge(dir, 0, ".github/workflows/relock.yml: pass, equal to the template relock-repin.yml", "0 not canonical", "", "::error") end

(* The new form of the library relock caller (repository-prototype#568: the text-lint-check.yml pin and its tools-ref copy) and the old form kept beside it for one cycle both pass, each by its own template's name *)
fn test_library_relock_both_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/library-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "relock.yml", "templates/relock.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "relock.yml", "templates/relock-before-text-lint.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nold-form\n")
in _judge(dir, 0, ".github/workflows/relock.yml: pass, equal to the template relock.yml", ".github/workflows/relock.yml: pass, equal to the template relock-before-text-lint.yml", "0 not canonical", "::error") end

(* The same for the compiler's regenerating caller (repository-prototype#568) *)
fn test_regenerating_relock_both_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/regenerate-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "relock.yml", "templates/relock-regenerate.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "41", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "relock.yml", "templates/relock-regenerate-before-text-lint.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "41", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nold-form\n")
in _judge(dir, 0, ".github/workflows/relock.yml: pass, equal to the template relock-regenerate.yml", ".github/workflows/relock.yml: pass, equal to the template relock-regenerate-before-text-lint.yml", "0 not canonical", "::error") end

(* The new form of pwa's repin caller (repository-prototype#567: the text-lint-check.yml pin and its tools-ref copy) and the old form kept beside it for one cycle both pass, each by its own template's name *)
fn test_repinning_relock_both_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/repin-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "relock.yml", "templates/relock-repin.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "13", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "relock.yml", "templates/relock-repin-before-text-lint.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "13", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nold-form\n")
in _judge(dir, 0, ".github/workflows/relock.yml: pass, equal to the template relock-repin.yml", ".github/workflows/relock.yml: pass, equal to the template relock-repin-before-text-lint.yml", "0 not canonical", "::error") end

(* The new form of quire's relock caller (repository-prototype#574: the text-lint-check.yml pin and its tools-ref copy) and the old form kept beside it for one cycle both pass, each by its own template's name *)
fn test_quire_relock_both_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "relock.yml", "templates/relock-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "17", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "relock.yml", "templates/relock-quire-before-text-lint.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "17", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nold-form\n")
in _judge(dir, 0, ".github/workflows/relock.yml: pass, equal to the template relock-quire.yml", ".github/workflows/relock.yml: pass, equal to the template relock-quire-before-text-lint.yml", "0 not canonical", "::error") end

(* Quire's check.yml, deploy.yml and mutation.yml (repository-prototype#651) are templates, not allowlisted hashes: the daily relock and Dependabot move their pins, so their bytes change at every move. Each passes with two different sets of pins, by its own template's name *)
fn test_quire_pinned_workflows_pass_with_any_pins (): bool = let
  val dir = "build/pin-audit-tests/quire-pinned"
  val () = _fresh(dir)
  val () = _plant(dir, "before")
  val () = _fill(dir, "before", "check.yml", "templates/check-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _fill(dir, "before", "deploy.yml", "templates/deploy-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _fill(dir, "before", "mutation.yml", "templates/mutation-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _plant(dir, "after")
  val () = _fill(dir, "after", "check.yml", "templates/check-quire.yml", "0123456789abcdef0123456789abcdef01234567", "repository-prototype main 0123456", "7", ~1)
  val () = _fill(dir, "after", "deploy.yml", "templates/deploy-quire.yml", "0123456789abcdef0123456789abcdef01234567", "v2.3.4", "7", ~1)
  val () = _fill(dir, "after", "mutation.yml", "templates/mutation-quire.yml", "0123456789abcdef0123456789abcdef01234567", "v2.3.4", "7", ~1)
  val () = _commit(dir, "before")
  val () = _commit(dir, "after")
  val () = _names(dir, "after\nbefore\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire.yml", ".github/workflows/deploy.yml: pass, equal to the template deploy-quire.yml", ".github/workflows/mutation.yml: pass, equal to the template mutation-quire.yml", "::error") end

(* This repository's check-aggregate-test.yml (repository-prototype#796) is a template, not an allowlisted hash: its four checkout pins move. It passes with two different sets of pins *)
fn test_check_aggregate_test_passes_with_any_pins (): bool = let
  val dir = "build/pin-audit-tests/check-aggregate-test"
  val () = _fresh(dir)
  val () = _plant(dir, "before")
  val () = _fill(dir, "before", "check-aggregate-test.yml", "templates/check-aggregate-test.yml", "89abcdef0123456789abcdef0123456789abcdef", "v4.4.0", "7", ~1)
  val () = _plant(dir, "after")
  val () = _fill(dir, "after", "check-aggregate-test.yml", "templates/check-aggregate-test.yml", "0123456789abcdef0123456789abcdef01234567", "v4.5.0", "7", ~1)
  val () = _commit(dir, "before")
  val () = _commit(dir, "after")
  val () = _names(dir, "after\nbefore\n")
in _judge(dir, 0, ".github/workflows/check-aggregate-test.yml: pass, equal to the template check-aggregate-test.yml", "0 not canonical", "", "::error") end

(* The nearest refused input: check-aggregate-test.yml with one byte of a non-pin line changed (offset 10 of the template, inside the header comment) is not canonical *)
fn test_check_aggregate_test_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/check-aggregate-test-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check-aggregate-test.yml", "templates/check-aggregate-test.yml", "89abcdef0123456789abcdef0123456789abcdef", "v4.4.0", "7", 10)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check-aggregate-test.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* This repository's verify.yml (repository-prototype#795) is a template, not an allowlisted hash: its checkout and setup action pins and the two commits it passes the setup action move. It passes with two different sets of pins *)
fn test_verify_passes_with_any_pins (): bool = let
  val dir = "build/pin-audit-tests/verify"
  val () = _fresh(dir)
  val () = _plant(dir, "before")
  val () = _fill(dir, "before", "verify.yml", "templates/verify.yml", "89abcdef0123456789abcdef0123456789abcdef", "v4.4.0", "7", ~1)
  val () = _plant(dir, "after")
  val () = _fill(dir, "after", "verify.yml", "templates/verify.yml", "0123456789abcdef0123456789abcdef01234567", "bats main, PR #300", "7", ~1)
  val () = _commit(dir, "before")
  val () = _commit(dir, "after")
  val () = _names(dir, "after\nbefore\n")
in _judge(dir, 0, ".github/workflows/verify.yml: pass, equal to the template verify.yml", "0 not canonical", "", "::error") end

(* The nearest refused input: verify.yml with one byte of a non-pin line changed (offset 10 of the template, inside `verify`) is not canonical *)
fn test_verify_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/verify-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "verify.yml", "templates/verify.yml", "89abcdef0123456789abcdef0123456789abcdef", "v4.4.0", "7", 10)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/verify.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's guidelines-lint.yml (repository-prototype#775, quire#1263) is a template, not an allowlisted hash: Dependabot moves its checkout pin. It passes with two different sets of pins *)
fn test_quire_guidelines_lint_passes_with_any_pins (): bool = let
  val dir = "build/pin-audit-tests/quire-guidelines-lint"
  val () = _fresh(dir)
  val () = _plant(dir, "before")
  val () = _fill(dir, "before", "guidelines-lint.yml", "templates/guidelines-lint-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "v7.0.1", "7", ~1)
  val () = _plant(dir, "after")
  val () = _fill(dir, "after", "guidelines-lint.yml", "templates/guidelines-lint-quire.yml", "0123456789abcdef0123456789abcdef01234567", "v7.1.0", "7", ~1)
  val () = _commit(dir, "before")
  val () = _commit(dir, "after")
  val () = _names(dir, "after\nbefore\n")
in _judge(dir, 0, ".github/workflows/guidelines-lint.yml: pass, equal to the template guidelines-lint-quire.yml", "0 not canonical", "", "::error") end

(* The nearest refused input: guidelines-lint.yml with one byte of a non-pin line changed (offset 10 of the template, inside the name) is not canonical *)
fn test_quire_guidelines_lint_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-guidelines-lint-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "guidelines-lint.yml", "templates/guidelines-lint-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "v7.0.1", "7", 10)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/guidelines-lint.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* This repository's relock-pins.yml (repository-prototype#794), the shared relock workflow, is a template, not an allowlisted hash: the eight third-party and bats `uses:` pins in it move at every relock. It passes with two different sets of pins *)
fn test_relock_pins_passes_with_any_pins (): bool = let
  val dir = "build/pin-audit-tests/relock-pins"
  val () = _fresh(dir)
  val () = _plant(dir, "before")
  val () = _fill(dir, "before", "relock-pins.yml", "templates/relock-pins.yml", "89abcdef0123456789abcdef0123456789abcdef", "v4.4.0", "7", ~1)
  val () = _plant(dir, "after")
  val () = _fill(dir, "after", "relock-pins.yml", "templates/relock-pins.yml", "0123456789abcdef0123456789abcdef01234567", "bats main", "7", ~1)
  val () = _commit(dir, "before")
  val () = _commit(dir, "after")
  val () = _names(dir, "after\nbefore\n")
in _judge(dir, 0, ".github/workflows/relock-pins.yml: pass, equal to the template relock-pins.yml", "0 not canonical", "", "::error") end

(* The nearest refused input: relock-pins.yml with one byte of a non-pin line changed (offset 10 of the template, inside the first comment) is not canonical *)
fn test_relock_pins_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/relock-pins-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "relock-pins.yml", "templates/relock-pins.yml", "89abcdef0123456789abcdef0123456789abcdef", "v4.4.0", "7", 10)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/relock-pins.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* This repository's publish.yml (repository-prototype#797), the reusable workflow every package's publish.yml calls, is a template, not an allowlisted hash: its checkout and setup action pins move. It passes with two different sets of pins *)
fn test_publish_reusable_passes_with_any_pins (): bool = let
  val dir = "build/pin-audit-tests/publish-reusable"
  val () = _fresh(dir)
  val () = _plant(dir, "before")
  val () = _fill(dir, "before", "publish.yml", "templates/publish-reusable.yml", "89abcdef0123456789abcdef0123456789abcdef", "v4.4.0", "7", ~1)
  val () = _plant(dir, "after")
  val () = _fill(dir, "after", "publish.yml", "templates/publish-reusable.yml", "0123456789abcdef0123456789abcdef01234567", "bats main, PR #300", "7", ~1)
  val () = _commit(dir, "before")
  val () = _commit(dir, "after")
  val () = _names(dir, "after\nbefore\n")
in _judge(dir, 0, ".github/workflows/publish.yml: pass, equal to the template publish-reusable.yml", "0 not canonical", "", "::error") end

(* The nearest refused input: the reusable publish.yml with one byte of a non-pin line changed (offset 10 of the template, inside the first comment) is not canonical *)
fn test_publish_reusable_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/publish-reusable-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "publish.yml", "templates/publish-reusable.yml", "89abcdef0123456789abcdef0123456789abcdef", "v4.4.0", "7", 10)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/publish.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The nearest refused input: quire's check.yml with one byte of a non-pin line changed (offset 5 of the template, the space after `name:` on its first line) is not canonical *)
fn test_quire_check_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* pwa's hunt.yml (repository-prototype#827) passes at any pins, equal to its template *)
fn test_hunt_workflow_passes_with_any_pins (): bool = let
  val dir = "build/pin-audit-tests/hunt-pinned"
  val () = _fresh(dir)
  val () = _plant(dir, "before")
  val () = _fill(dir, "before", "hunt.yml", "templates/hunt.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _commit(dir, "before")
  val () = _names(dir, "before\n")
in _judge(dir, 0, ".github/workflows/hunt.yml: pass, equal to the template hunt.yml", "1 passed by a template, 0 not canonical", "0 over the bound, 0 unreadable", "::error") end

(* The nearest refused input: hunt.yml with one byte of a non-pin line changed (offset 5, inside `Hunts`) is not canonical *)
fn test_hunt_workflow_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/hunt-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "hunt.yml", "templates/hunt.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/hunt.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* pwa's play-release.yml (repository-prototype#462), the reusable workflow quire's play-internal job calls by commit, and relock-android-test.yml (repository-prototype#1045, bats-lang/pwa#168), the test of the relock's Android SDK pins, are templates, not allowlisted hashes: the relock and Dependabot move their action pins. Each passes with two different sets of pins *)
fn test_play_release_workflow_passes_with_any_pins (): bool = let
  val dir = "build/pin-audit-tests/play-release-pinned"
  val () = _fresh(dir)
  val () = _plant(dir, "before")
  val () = _fill(dir, "before", "play-release.yml", "templates/play-release.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _fill(dir, "before", "relock-android-test.yml", "templates/relock-android-test.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _plant(dir, "after")
  val () = _fill(dir, "after", "play-release.yml", "templates/play-release.yml", "0123456789abcdef0123456789abcdef01234567", "v2.0.0", "7", ~1)
  val () = _fill(dir, "after", "relock-android-test.yml", "templates/relock-android-test.yml", "0123456789abcdef0123456789abcdef01234567", "v2.0.0", "7", ~1)
  val () = _commit(dir, "before")
  val () = _commit(dir, "after")
  val () = _names(dir, "after\nbefore\n")
in _judge(dir, 0, ".github/workflows/play-release.yml: pass, equal to the template play-release.yml", ".github/workflows/relock-android-test.yml: pass, equal to the template relock-android-test.yml", "0 not canonical", "::error") end

(* The nearest refused input: play-release.yml and relock-android-test.yml, each with one byte of a non-pin line changed (offset 5, inside the first comment), are each not canonical *)
fn test_play_release_workflow_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/play-release-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "play-release.yml", "templates/play-release.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", 5)
  val () = _fill(dir, "changed", "relock-android-test.yml", "templates/relock-android-test.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/play-release.yml: not canonical", "::error title=pin audit::changed: .github/workflows/relock-android-test.yml: not canonical", "2 not canonical", "pass, equal") end

(* pwa's check.yml (repository-prototype#793) is a template, not an allowlisted hash: the relock and Dependabot move its pins. It passes with two different sets of pins, by its template's name *)
fn test_pwa_check_passes_with_any_pins (): bool = let
  val dir = "build/pin-audit-tests/pwa-check"
  val () = _fresh(dir)
  val () = _plant(dir, "before")
  val () = _fill(dir, "before", "check.yml", "templates/check-pwa.yml", "89abcdef0123456789abcdef0123456789abcdef", "v7.0.1", "7", ~1)
  val () = _plant(dir, "after")
  val () = _fill(dir, "after", "check.yml", "templates/check-pwa.yml", "0123456789abcdef0123456789abcdef01234567", "bats 0123456 (#287)", "7", ~1)
  val () = _commit(dir, "before")
  val () = _commit(dir, "after")
  val () = _names(dir, "after\nbefore\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-pwa.yml", "2 passed by a template", "0 not canonical", "::error") end

(* The nearest refused input: pwa's check.yml with one byte of a non-pin line changed (offset 5 of the template, inside `check`) is not canonical *)
fn test_pwa_check_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/pwa-check-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-pwa.yml", "89abcdef0123456789abcdef0123456789abcdef", "v7.0.1", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The new form of pwa's check.yml (bats-lang/pwa#354: the job e2e-setup-shallow) and the old form kept beside it for one cycle both pass, each by its own template's name *)
fn test_pwa_check_both_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/pwa-check-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "check.yml", "templates/check-pwa.yml", "89abcdef0123456789abcdef0123456789abcdef", "v7.0.1", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "check.yml", "templates/check-pwa-before-e2e-setup-shallow.yml", "89abcdef0123456789abcdef0123456789abcdef", "v7.0.1", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nold-form\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-pwa.yml", ".github/workflows/check.yml: pass, equal to the template check-pwa-before-e2e-setup-shallow.yml", "0 not canonical", "::error") end

(* The new form of pwa's check.yml (bats-lang/pwa#361: the step gen-pwa e2e-waits, after gen-pwa pages) and the old form kept beside it for one cycle both pass, each by its own template's name (keyword: e2e waits) *)
fn test_pwa_check_e2e_waits_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/pwa-check-e2e-waits-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "check.yml", "templates/check-pwa.yml", "89abcdef0123456789abcdef0123456789abcdef", "v7.0.1", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "check.yml", "templates/check-pwa-before-e2e-waits.yml", "89abcdef0123456789abcdef0123456789abcdef", "v7.0.1", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nold-form\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-pwa.yml", ".github/workflows/check.yml: pass, equal to the template check-pwa-before-e2e-waits.yml", "0 not canonical", "::error") end

(* The nearest refused input for pwa's old form: one byte changed inside `check` is not canonical *)
fn test_pwa_check_old_form_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/pwa-check-old-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-pwa-before-e2e-setup-shallow.yml", "89abcdef0123456789abcdef0123456789abcdef", "v7.0.1", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The new form of quire's check.yml (repository-prototype#653: the step that puts the smoke probes beside the Android project) and the old form kept beside it for one cycle both pass, each by its own template's name *)
fn test_quire_check_both_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "check.yml", "templates/check-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "check.yml", "templates/check-quire-before-android-probes.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nold-form\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-before-android-probes.yml", "0 not canonical", "::error") end

(* The nearest refused input for the old form: one byte changed inside `check` is not canonical *)
fn test_quire_check_old_form_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-old-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-before-android-probes.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The new form of quire's check.yml (repository-prototype#674: the upload-retry steps of quire#1110) and the old form kept beside it for one cycle both pass, each by its own template's name *)
fn test_quire_check_upload_retry_both_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-retry-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "check.yml", "templates/check-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "check.yml", "templates/check-quire-before-upload-retry.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nold-form\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-before-upload-retry.yml", "0 not canonical", "::error") end

(* The nearest refused input for the form before the upload retry: one byte changed inside `check` is not canonical *)
fn test_quire_check_before_upload_retry_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-retry-old-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-before-upload-retry.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The new form of quire's check.yml (quire#884: the Review churn tests step) and the old form kept beside it for one cycle both pass, each by its own template's name *)
fn test_quire_check_review_churn_both_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-churn-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "check.yml", "templates/check-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "check.yml", "templates/check-quire-before-review-churn.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nold-form\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-before-review-churn.yml", "0 not canonical", "::error") end

(* The nearest refused input for the form before the review churn step: one byte changed inside `check` is not canonical *)
fn test_quire_check_before_review_churn_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-churn-old-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-before-review-churn.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The new form of quire's check.yml (quire#1195: the job clock is the bats program job-clock) and the old form kept beside it for one cycle both pass, each by its own template's name *)
fn test_quire_check_job_clock_both_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-job-clock-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "check.yml", "templates/check-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "check.yml", "templates/check-quire-before-job-clock.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nold-form\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-before-job-clock.yml", "0 not canonical", "::error") end

(* The nearest refused input for the form before the job-clock program: one byte changed inside `check` is not canonical *)
fn test_quire_check_before_job_clock_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-job-clock-old-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-before-job-clock.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The new forms of quire's check.yml and deploy.yml (quire#923: the sync clients command is built and run) and the old forms kept beside them for one cycle both pass, each by its own template's name *)
fn test_quire_sync_clients_both_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-sync-clients-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "check.yml", "templates/check-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _fill(dir, "new-form", "deploy.yml", "templates/deploy-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "check.yml", "templates/check-quire-before-sync-clients.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _fill(dir, "old-form", "deploy.yml", "templates/deploy-quire-before-sync-clients.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _plant(dir, "comments-new-form")
  val () = _fill(dir, "comments-new-form", "check.yml", "templates/check-quire-before-comments.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _fill(dir, "comments-new-form", "deploy.yml", "templates/deploy-quire-before-comments.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _plant(dir, "comments-old-form")
  val () = _fill(dir, "comments-old-form", "check.yml", "templates/check-quire-before-comments-before-sync-clients.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _fill(dir, "comments-old-form", "deploy.yml", "templates/deploy-quire-before-comments-before-sync-clients.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _plant(dir, "shell-clock-form")
  val () = _fill(dir, "shell-clock-form", "check.yml", "templates/check-quire-before-comments-sync-clients-before-job-clock.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _commit(dir, "comments-new-form")
  val () = _commit(dir, "comments-old-form")
  val () = _commit(dir, "shell-clock-form")
  val () = _names(dir, "new-form\nold-form\ncomments-new-form\ncomments-old-form\nshell-clock-form\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-before-comments-sync-clients-before-job-clock.yml", ".github/workflows/deploy.yml: pass, equal to the template deploy-quire-before-comments-before-sync-clients.yml", "0 not canonical", "::error") end

(* The nearest refused input for the form before the sync clients command: one byte changed inside `deploy` is not canonical *)
fn test_quire_deploy_before_sync_clients_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-deploy-sync-clients-old-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "deploy.yml", "templates/deploy-quire-before-sync-clients.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/deploy.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The new form of quire's check.yml (quire#1113: the job checked, the memo transfer) and the old form kept beside it for one cycle both pass, each by its own template's name *)
fn test_quire_check_memo_transfer_both_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-memo-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "check.yml", "templates/check-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "check.yml", "templates/check-quire-before-memo-transfer.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nold-form\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-before-memo-transfer.yml", "0 not canonical", "::error") end

(* The nearest refused input for the form before the memo transfer: one byte changed inside `check` is not canonical *)
fn test_quire_check_before_memo_transfer_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-memo-old-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-before-memo-transfer.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The new form of quire's check.yml (repository-prototype#661: the comment above the smoke probes step as one line with the keyword android lock) and the old form with the comment over four lines, kept beside it for one cycle, both pass, each by its own template's name *)
fn test_quire_check_probes_comment_both_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-probes-comment-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "check.yml", "templates/check-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "check.yml", "templates/check-quire-before-probes-comment.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nold-form\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-before-probes-comment.yml", "0 not canonical", "::error") end

(* The nearest refused input for the probes-comment form: one byte changed inside `check` is not canonical *)
fn test_quire_check_before_probes_comment_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-probes-comment-old-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-before-probes-comment.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The form of quire's check.yml before the smoke probes step (quire's main until quire#1127 merges) is kept beside the new one for one cycle and passes by its own template's name *)
fn test_quire_check_probes_both_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-probes-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "check.yml", "templates/check-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "check.yml", "templates/check-quire-before-probes.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nold-form\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-before-probes.yml", "0 not canonical", "::error") end

(* The nearest refused input for the probes form: one byte changed inside `check` is not canonical *)
fn test_quire_check_before_probes_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-probes-old-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-before-probes.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The new form of quire's check.yml (quire#1127: the smoke probes copied in build) and the old form kept beside it for one cycle both pass, each by its own template's name *)
fn test_quire_check_smoke_probes_both_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-smoke-probes-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "check.yml", "templates/check-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "check.yml", "templates/check-quire-before-smoke-probes.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nold-form\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-before-smoke-probes.yml", "0 not canonical", "::error") end

(* The nearest refused input for the form before the smoke probes: one byte changed inside `check` is not canonical *)
fn test_quire_check_before_smoke_probes_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-smoke-probes-old-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-before-smoke-probes.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The new form of quire's check.yml (quire#1152: e2e-setup at pwa 0e5f4b0, no playwright-minimum) and the older forms kept beside it for one cycle (the stripped one and quire's own, with comments) all pass, each by its own template's name *)
fn test_quire_check_e2e_tool_built_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-e2e-tool-built-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "check.yml", "templates/check-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "check.yml", "templates/check-quire-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "comments-old-form")
  val () = _fill(dir, "comments-old-form", "check.yml", "templates/check-quire-before-comments-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _commit(dir, "comments-old-form")
  val () = _names(dir, "new-form\nold-form\ncomments-old-form\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-before-comments-before-e2e-tool-built.yml", "::error") end

(* The nearest refused input for the form before quire#1152: one byte changed inside `check` is not canonical *)
fn test_quire_check_before_e2e_tool_built_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-e2e-tool-built-old-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's check.yml with comments: the new form (check-ready, no playwright-minimum), quire#1152 before quire#1232 (no check-ready, no playwright-minimum) and quire's main before both (no check-ready, playwright-minimum) all pass, each by its own template's name *)
fn test_quire_check_e2e_tool_built_before_check_ready_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-e2e-tool-built-check-ready-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "check.yml", "templates/check-quire-before-comments.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "e2e-first")
  val () = _fill(dir, "e2e-first", "check.yml", "templates/check-quire-e2e-tool-built-before-check-ready.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "before-both")
  val () = _fill(dir, "before-both", "check.yml", "templates/check-quire-before-check-ready.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "e2e-first")
  val () = _commit(dir, "before-both")
  val () = _names(dir, "new-form\ne2e-first\nbefore-both\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-before-comments.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-e2e-tool-built-before-check-ready.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-before-check-ready.yml", "::error") end

(* The nearest refused input for quire#1152 before quire#1232: one byte changed inside `check` is not canonical *)
fn test_quire_check_e2e_tool_built_before_check_ready_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-e2e-tool-built-before-check-ready-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-e2e-tool-built-before-check-ready.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's check.yml with its e2e step as one ci-groups call (quire#1202, quire#1243): the new form, quire#1243 on quire's main and quire's main before it all pass, each by its own template's name *)
fn test_quire_check_ci_groups_e2e_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-ci-groups-e2e-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "check.yml", "templates/check-quire-before-comments.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "on-main")
  val () = _fill(dir, "on-main", "check.yml", "templates/check-quire-ci-groups-e2e-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "main")
  val () = _fill(dir, "main", "check.yml", "templates/check-quire-before-comments-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "on-main")
  val () = _commit(dir, "main")
  val () = _names(dir, "new-form\non-main\nmain\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-before-comments.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-ci-groups-e2e-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-before-comments-before-e2e-tool-built.yml", "::error") end

(* The nearest refused input for quire#1243 on quire's main: one byte changed inside `check` is not canonical *)
fn test_quire_check_ci_groups_e2e_before_e2e_tool_built_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-ci-groups-e2e-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-ci-groups-e2e-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's check.yml whose check job has no shell steps (quire#1201, quire#1245) on quire#1243's form: it, quire#1243's form and quire's main all pass, each by its own template's name *)
fn test_quire_check_job_no_shell_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-job-no-shell-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "no-shell")
  val () = _fill(dir, "no-shell", "check.yml", "templates/check-quire-check-job-no-shell-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "ci-groups")
  val () = _fill(dir, "ci-groups", "check.yml", "templates/check-quire-ci-groups-e2e-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "main")
  val () = _fill(dir, "main", "check.yml", "templates/check-quire-before-comments-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "no-shell")
  val () = _commit(dir, "ci-groups")
  val () = _commit(dir, "main")
  val () = _names(dir, "no-shell\nci-groups\nmain\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-check-job-no-shell-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-ci-groups-e2e-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-before-comments-before-e2e-tool-built.yml", "::error") end

(* The nearest refused input for quire#1245: one byte of the app's aggregate step changed (offset 36739, `jobs: app`) is not canonical *)
fn test_quire_check_job_no_shell_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-job-no-shell-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-check-job-no-shell-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 36739)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's check.yml whose e2e evidence check is a bats program (quire#1193, quire#1249) on quire#1245's form: it, quire#1245's form and quire#1243's form all pass, each by its own template's name *)
fn test_quire_check_evidence_check_bats_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-evidence-check-bats-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "evidence")
  val () = _fill(dir, "evidence", "check.yml", "templates/check-quire-evidence-check-bats-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "no-shell")
  val () = _fill(dir, "no-shell", "check.yml", "templates/check-quire-check-job-no-shell-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "ci-groups")
  val () = _fill(dir, "ci-groups", "check.yml", "templates/check-quire-ci-groups-e2e-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "evidence")
  val () = _commit(dir, "no-shell")
  val () = _commit(dir, "ci-groups")
  val () = _names(dir, "evidence\nno-shell\nci-groups\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-evidence-check-bats-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-check-job-no-shell-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-ci-groups-e2e-before-e2e-tool-built.yml", "::error") end

(* The nearest refused input for quire#1249: one byte of the evidence check's working directory changed (offset 27634, `tools/evidence-check`) is not canonical *)
fn test_quire_check_evidence_check_bats_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-evidence-check-bats-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-evidence-check-bats-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 27634)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's check.yml whose e2e job checks out two commits deep for the bats setup action (repository-prototype#866, quire#1249) on quire#1249's first form: it, quire#1249's first form and quire#1245's form all pass, each by its own template's name *)
fn test_quire_check_e2e_checkout_depth_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-e2e-checkout-depth-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "depth")
  val () = _fill(dir, "depth", "check.yml", "templates/check-quire-e2e-checkout-depth-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "evidence")
  val () = _fill(dir, "evidence", "check.yml", "templates/check-quire-evidence-check-bats-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "no-shell")
  val () = _fill(dir, "no-shell", "check.yml", "templates/check-quire-check-job-no-shell-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "depth")
  val () = _commit(dir, "evidence")
  val () = _commit(dir, "no-shell")
  val () = _names(dir, "depth\nevidence\nno-shell\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-e2e-checkout-depth-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-evidence-check-bats-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-check-job-no-shell-before-e2e-tool-built.yml", "::error") end

(* The nearest refused input for repository-prototype#866: the e2e checkout's depth changed (offset 25777, the `2` of `fetch-depth: 2`) is not canonical *)
fn test_quire_check_e2e_checkout_depth_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-e2e-checkout-depth-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-e2e-checkout-depth-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 25777)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's check.yml whose book to share is made by a script of quire (quire#1199, quire#1251) on quire#1249's form: it, quire#1249's form and quire#1245's form all pass, each by its own template's name *)
fn test_quire_check_smoke_share_script_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-smoke-share-script-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "smoke")
  val () = _fill(dir, "smoke", "check.yml", "templates/check-quire-smoke-share-script-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "evidence")
  val () = _fill(dir, "evidence", "check.yml", "templates/check-quire-evidence-check-bats-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "no-shell")
  val () = _fill(dir, "no-shell", "check.yml", "templates/check-quire-check-job-no-shell-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "smoke")
  val () = _commit(dir, "evidence")
  val () = _commit(dir, "no-shell")
  val () = _names(dir, "smoke\nevidence\nno-shell\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-smoke-share-script-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-evidence-check-bats-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-check-job-no-shell-before-e2e-tool-built.yml", "::error") end

(* The nearest refused input for quire#1251: one byte of the script's path changed (offset 13862, `e2e/make-smoke-share.js`) is not canonical *)
fn test_quire_check_smoke_share_script_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-smoke-share-script-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-smoke-share-script-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 13862)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's check.yml of quire#1251 on quire#1249's depth-2 e2e checkout (repository-prototype#868): it, its depth-1 form and the earlier depth-2 form all pass, each by its own template's name *)
fn test_quire_check_smoke_share_script_depth_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-smoke-share-script-depth-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "depth")
  val () = _fill(dir, "depth", "check.yml", "templates/check-quire-smoke-share-script-e2e-checkout-depth-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "shallow")
  val () = _fill(dir, "shallow", "check.yml", "templates/check-quire-smoke-share-script-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "earlier")
  val () = _fill(dir, "earlier", "check.yml", "templates/check-quire-e2e-checkout-depth-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "depth")
  val () = _commit(dir, "shallow")
  val () = _commit(dir, "earlier")
  val () = _names(dir, "depth\nshallow\nearlier\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-smoke-share-script-e2e-checkout-depth-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-smoke-share-script-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-e2e-checkout-depth-before-e2e-tool-built.yml", "::error") end

(* The nearest refused input for repository-prototype#868: the e2e checkout's depth changed (offset 25598, the `2` of `fetch-depth: 2`) is not canonical *)
fn test_quire_check_smoke_share_script_depth_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-smoke-share-script-depth-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-smoke-share-script-e2e-checkout-depth-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 25598)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's check.yml whose step `Verify PWA output` is gone, its checks made by gen-pwa (quire#1198, quire#1252) on quire#1251's form: it, quire#1251's form and quire#1249's form all pass, each by its own template's name *)
fn test_quire_check_gen_pwa_check_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-gen-pwa-check-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "gen-pwa")
  val () = _fill(dir, "gen-pwa", "check.yml", "templates/check-quire-gen-pwa-check-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "smoke")
  val () = _fill(dir, "smoke", "check.yml", "templates/check-quire-smoke-share-script-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "evidence")
  val () = _fill(dir, "evidence", "check.yml", "templates/check-quire-evidence-check-bats-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "gen-pwa")
  val () = _commit(dir, "smoke")
  val () = _commit(dir, "evidence")
  val () = _names(dir, "gen-pwa\nsmoke\nevidence\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-gen-pwa-check-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-smoke-share-script-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-evidence-check-bats-before-e2e-tool-built.yml", "::error") end

(* The nearest refused input for quire#1252: one byte of the comment that now follows `Check the version` changed (offset 13123, `A book`) is not canonical *)
fn test_quire_check_gen_pwa_check_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-gen-pwa-check-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-gen-pwa-check-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 13123)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's check.yml of quire#1252 on quire#1249's depth-2 e2e checkout (repository-prototype#870): it, its depth-1 form and the earlier depth-2 form all pass, each by its own template's name *)
fn test_quire_check_gen_pwa_check_depth_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-gen-pwa-check-depth-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "depth")
  val () = _fill(dir, "depth", "check.yml", "templates/check-quire-gen-pwa-check-e2e-checkout-depth-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "shallow")
  val () = _fill(dir, "shallow", "check.yml", "templates/check-quire-gen-pwa-check-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "earlier")
  val () = _fill(dir, "earlier", "check.yml", "templates/check-quire-smoke-share-script-e2e-checkout-depth-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "depth")
  val () = _commit(dir, "shallow")
  val () = _commit(dir, "earlier")
  val () = _names(dir, "depth\nshallow\nearlier\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-gen-pwa-check-e2e-checkout-depth-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-gen-pwa-check-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-smoke-share-script-e2e-checkout-depth-before-e2e-tool-built.yml", "::error") end

(* The nearest refused input for repository-prototype#870: the e2e checkout's depth changed (offset 24969, the `2` of `fetch-depth: 2`) is not canonical *)
fn test_quire_check_gen_pwa_check_depth_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-gen-pwa-check-depth-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-gen-pwa-check-e2e-checkout-depth-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 24969)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's check.yml whose step `The queue run's number` calls the bats program tools/run-id (quire#1200, quire#1253) on quire#1252's form: it, quire#1252's form and quire#1251's form all pass, each by its own template's name *)
fn test_quire_check_run_id_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-run-id-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "run-id")
  val () = _fill(dir, "run-id", "check.yml", "templates/check-quire-run-id-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "gen-pwa")
  val () = _fill(dir, "gen-pwa", "check.yml", "templates/check-quire-gen-pwa-check-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "smoke")
  val () = _fill(dir, "smoke", "check.yml", "templates/check-quire-smoke-share-script-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "run-id")
  val () = _commit(dir, "gen-pwa")
  val () = _commit(dir, "smoke")
  val () = _names(dir, "run-id\ngen-pwa\nsmoke\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-run-id-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-gen-pwa-check-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-smoke-share-script-before-e2e-tool-built.yml", "::error") end

(* The nearest refused input for quire#1253: one byte of the new step's name changed (offset 4765, the `B` of `Build the run id command`) is not canonical *)
fn test_quire_check_run_id_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-run-id-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-run-id-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 4765)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's check.yml of quire#1253 on quire#1249's depth-2 e2e checkout (repository-prototype#872): it, its depth-1 form and the earlier depth-2 form all pass, each by its own template's name *)
fn test_quire_check_run_id_depth_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-run-id-depth-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "depth")
  val () = _fill(dir, "depth", "check.yml", "templates/check-quire-run-id-e2e-checkout-depth-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "shallow")
  val () = _fill(dir, "shallow", "check.yml", "templates/check-quire-run-id-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "earlier")
  val () = _fill(dir, "earlier", "check.yml", "templates/check-quire-gen-pwa-check-e2e-checkout-depth-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "depth")
  val () = _commit(dir, "shallow")
  val () = _commit(dir, "earlier")
  val () = _names(dir, "depth\nshallow\nearlier\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-run-id-e2e-checkout-depth-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-run-id-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-gen-pwa-check-e2e-checkout-depth-before-e2e-tool-built.yml", "::error") end

(* The nearest refused input for repository-prototype#872: the e2e checkout's depth changed (offset 25572, the `2` of `fetch-depth: 2`) is not canonical *)
fn test_quire_check_run_id_depth_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-run-id-depth-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-run-id-e2e-checkout-depth-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 25572)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's check.yml whose two steps of a base commit call ci-groups by the event's name (quire#1196, quire#1254) on quire#1253's form: it, quire#1252's form and quire#1251's form all pass, each by its own template's name *)
fn test_quire_check_ci_groups_base_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-ci-groups-base-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "ci-groups-base")
  val () = _fill(dir, "ci-groups-base", "check.yml", "templates/check-quire-ci-groups-base-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "gen-pwa")
  val () = _fill(dir, "gen-pwa", "check.yml", "templates/check-quire-gen-pwa-check-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "smoke")
  val () = _fill(dir, "smoke", "check.yml", "templates/check-quire-smoke-share-script-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "ci-groups-base")
  val () = _commit(dir, "gen-pwa")
  val () = _commit(dir, "smoke")
  val () = _names(dir, "ci-groups-base\ngen-pwa\nsmoke\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-ci-groups-base-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-gen-pwa-check-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-smoke-share-script-before-e2e-tool-built.yml", "::error") end

(* The nearest refused input for quire#1254: one byte of the new call changed (offset 6988, the `p` of `plan-event`) is not canonical *)
fn test_quire_check_ci_groups_base_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-ci-groups-base-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-ci-groups-base-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 6988)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's check.yml of quire#1254 on quire#1249's depth-2 e2e checkout (repository-prototype#874): it, its depth-1 form and the earlier depth-2 form all pass, each by its own template's name *)
fn test_quire_check_ci_groups_base_depth_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-ci-groups-base-depth-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "depth")
  val () = _fill(dir, "depth", "check.yml", "templates/check-quire-ci-groups-base-e2e-checkout-depth-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "shallow")
  val () = _fill(dir, "shallow", "check.yml", "templates/check-quire-ci-groups-base-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "earlier")
  val () = _fill(dir, "earlier", "check.yml", "templates/check-quire-run-id-e2e-checkout-depth-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "depth")
  val () = _commit(dir, "shallow")
  val () = _commit(dir, "earlier")
  val () = _names(dir, "depth\nshallow\nearlier\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-ci-groups-base-e2e-checkout-depth-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-ci-groups-base-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-run-id-e2e-checkout-depth-before-e2e-tool-built.yml", "::error") end

(* The nearest refused input for repository-prototype#874: the e2e checkout's depth changed (offset 25214, the `2` of `fetch-depth: 2`) is not canonical *)
fn test_quire_check_ci_groups_base_depth_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-ci-groups-base-depth-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-ci-groups-base-e2e-checkout-depth-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 25214)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's check.yml whose job clock is the bats program job-clock (quire#1195, quire#1262) on quire#1254's form: it, quire#1252's form and quire#1251's form all pass, each by its own template's name *)
fn test_quire_check_job_clock_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-job-clock-e2e-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "job-clock")
  val () = _fill(dir, "job-clock", "check.yml", "templates/check-quire-job-clock-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "gen-pwa")
  val () = _fill(dir, "gen-pwa", "check.yml", "templates/check-quire-gen-pwa-check-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "smoke")
  val () = _fill(dir, "smoke", "check.yml", "templates/check-quire-smoke-share-script-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "job-clock")
  val () = _commit(dir, "gen-pwa")
  val () = _commit(dir, "smoke")
  val () = _names(dir, "job-clock\ngen-pwa\nsmoke\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-job-clock-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-gen-pwa-check-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-smoke-share-script-before-e2e-tool-built.yml", "::error") end

(* The nearest refused input for quire#1262: one byte of the new call changed (offset 5636, the `j` of the first `job_clock` call) is not canonical *)
fn test_quire_check_job_clock_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-job-clock-e2e-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-job-clock-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 5636)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's check.yml whose sync clients step is the bats program sync-clients (quire#923, quire#1268) on quire#1262's form: it, quire#1253's form and quire#1252's form all pass, each by its own template's name *)
fn test_quire_check_sync_clients_command_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-sync-clients-command-e2e-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "sync-clients")
  val () = _fill(dir, "sync-clients", "check.yml", "templates/check-quire-sync-clients-command-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "run-id")
  val () = _fill(dir, "run-id", "check.yml", "templates/check-quire-run-id-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "gen-pwa")
  val () = _fill(dir, "gen-pwa", "check.yml", "templates/check-quire-gen-pwa-check-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "sync-clients")
  val () = _commit(dir, "run-id")
  val () = _commit(dir, "gen-pwa")
  val () = _names(dir, "sync-clients\nrun-id\ngen-pwa\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-sync-clients-command-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-run-id-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-gen-pwa-check-before-e2e-tool-built.yml", "::error") end

(* The nearest refused input for quire#1268: one byte of the new call changed (offset 13169, the `s` of the `sync_clients` call) is not canonical *)
fn test_quire_check_sync_clients_command_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-sync-clients-command-e2e-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-sync-clients-command-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 13169)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's check.yml whose build job runs the record generator's tests (quire#920, quire#1269) on quire#1268's form: it, quire#1268's form, quire#1253's form and quire#1252's form all pass, each by its own template's name *)
fn test_quire_check_record_generator_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-record-generator-e2e-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "record-gen")
  val () = _fill(dir, "record-gen", "check.yml", "templates/check-quire-record-generator-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "sync-clients")
  val () = _fill(dir, "sync-clients", "check.yml", "templates/check-quire-sync-clients-command-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "run-id")
  val () = _fill(dir, "run-id", "check.yml", "templates/check-quire-run-id-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "gen-pwa")
  val () = _fill(dir, "gen-pwa", "check.yml", "templates/check-quire-gen-pwa-check-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "record-gen")
  val () = _commit(dir, "sync-clients")
  val () = _commit(dir, "run-id")
  val () = _commit(dir, "gen-pwa")
  val () = _names(dir, "record-gen\nsync-clients\nrun-id\ngen-pwa\n")
  val newest = _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-record-generator-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-sync-clients-command-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-run-id-before-e2e-tool-built.yml", "::error")
  (* A second run of the audit clones again, so the first run's clones go *)
  val _ = run_ok("rm", args3(arg_text("-rf"), arg_text("--"), join_text2(dir, "/audit-clones")))
  val oldest = _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-gen-pwa-check-before-e2e-tool-built.yml", "4 passed by a template", "0 not canonical", "::error")
in newest && oldest end

(* The nearest refused input for quire#1269: one byte of the new step changed (offset 19225, the `r` of `tools/record-gen`) is not canonical *)
fn test_quire_check_record_generator_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-record-generator-e2e-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-record-generator-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 19225)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's check.yml whose memo artifact keeps its hidden mark (quire#1274, quire#1289) on quire#1269's form: it, quire#1269's form, quire#1268's form and quire#1253's form all pass, each by its own template's name *)
fn test_quire_check_memo_mark_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-memo-mark-e2e-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "memo-mark")
  val () = _fill(dir, "memo-mark", "check.yml", "templates/check-quire-memo-mark-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "record-gen")
  val () = _fill(dir, "record-gen", "check.yml", "templates/check-quire-record-generator-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "sync-clients")
  val () = _fill(dir, "sync-clients", "check.yml", "templates/check-quire-sync-clients-command-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "run-id")
  val () = _fill(dir, "run-id", "check.yml", "templates/check-quire-run-id-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "memo-mark")
  val () = _commit(dir, "record-gen")
  val () = _commit(dir, "sync-clients")
  val () = _commit(dir, "run-id")
  val () = _names(dir, "memo-mark\nrecord-gen\nsync-clients\nrun-id\n")
  val newest = _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-memo-mark-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-record-generator-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-sync-clients-command-before-e2e-tool-built.yml", "::error")
  (* A second run of the audit clones again, so the first run's clones go *)
  val _ = run_ok("rm", args3(arg_text("-rf"), arg_text("--"), join_text2(dir, "/audit-clones")))
  val oldest = _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-run-id-before-e2e-tool-built.yml", "4 passed by a template", "0 not canonical", "::error")
in newest && oldest end

(* The nearest refused input for quire#1289: one byte of the new line changed (offset 25400, the `i` of `include-hidden-files`) is not canonical *)
fn test_quire_check_memo_mark_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-memo-mark-e2e-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-memo-mark-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 25400)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's check.yml whose Play signing SHA-1 step calls the sync clients command (quire#1197) on quire#1289's form: it, quire#1289's form, quire#1269's form and quire#923's form all pass, each by its own template's name *)
fn test_quire_check_sync_clients_check_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-sync-clients-check-e2e-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "clients-check")
  val () = _fill(dir, "clients-check", "check.yml", "templates/check-quire-sync-clients-check-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "memo-mark")
  val () = _fill(dir, "memo-mark", "check.yml", "templates/check-quire-memo-mark-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "record-gen")
  val () = _fill(dir, "record-gen", "check.yml", "templates/check-quire-record-generator-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "sync-clients")
  val () = _fill(dir, "sync-clients", "check.yml", "templates/check-quire-sync-clients-command-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "clients-check")
  val () = _commit(dir, "memo-mark")
  val () = _commit(dir, "record-gen")
  val () = _commit(dir, "sync-clients")
  val () = _names(dir, "clients-check\nmemo-mark\nrecord-gen\nsync-clients\n")
  val newest = _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-sync-clients-check-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-memo-mark-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-record-generator-before-e2e-tool-built.yml", "::error")
  (* A second run of the audit clones again, so the first run's clones go *)
  val _ = run_ok("rm", args3(arg_text("-rf"), arg_text("--"), join_text2(dir, "/audit-clones")))
  val oldest = _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-sync-clients-command-before-e2e-tool-built.yml", "4 passed by a template", "0 not canonical", "::error")
in newest && oldest end

(* The nearest refused input for quire#1197: one byte of the new step changed (offset 13147, the `g` of `--github-output`) is not canonical *)
fn test_quire_check_sync_clients_check_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-sync-clients-check-e2e-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-sync-clients-check-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 13147)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's check.yml whose static and e2e matrices have only the groups with something to run (quire#1274) on the form of quire#1197: it and quire#1197's form pass, each by its own template's name *)
fn test_quire_check_matrix_jobs_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-matrix-jobs-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "matrix-jobs")
  val () = _fill(dir, "matrix-jobs", "check.yml", "templates/check-quire-matrix-jobs-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "clients-check")
  val () = _fill(dir, "clients-check", "check.yml", "templates/check-quire-sync-clients-check-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "matrix-jobs")
  val () = _commit(dir, "clients-check")
  val () = _names(dir, "matrix-jobs\nclients-check\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-matrix-jobs-before-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-sync-clients-check-before-e2e-tool-built.yml", "2 passed by a template", "::error") end

(* The nearest refused input for quire#1274: one byte of the new matrix output changed (offset 6511, the `j` of `static_jobs`) is not canonical *)
fn test_quire_check_matrix_jobs_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-matrix-jobs-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-matrix-jobs-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 6511)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Whether the template at the path, read whole, holds the one text and lacks the other *)
fn _template_has_lacks {path_len,has_len,lacks_len:nat | path_len < 4096}
  (template_path: string path_len, has: string has_len, lacks: string lacks_len): bool = let
  var template : $B.builder(0) = $B.create()
  val @(ended, _) = read_constant(template_path, template)
  val @(template_array, template_len) = $B.to_arr(template)
  val @(template_frozen, template_view) = $A.freeze<byte>(template_array)
  val whole = (case+ ended of | Read_whole() => true | Read_too_long() => false | Read_failed() => false): bool
  val good = whole && output_has(template_view, template_len, has) && output_lacks(template_view, template_len, lacks): bool
  val () = $A.drop<byte>(template_frozen, template_view)
  val () = $A.free<byte>($A.thaw<byte>(template_frozen))
  val () = if good then () else println! ("FAIL ", template_path, ": read whole: ", whole, ", wanted to hold: ", has, " | and to lack: ", lacks)
in good end

(* Quire's guidelines-lint.yml runs when the body of a pull request is edited (quire#1617), not when only its title or base is, in the group of the pull request's
   comments, and takes the script from the default branch, as a comment's run does: a pull_request run would else check out the pull request's own. A comment does
   not cancel the edit's run in progress, whose cancelled `lint` would stay on the pull request's head: a comment's own run is on the default branch's *)
fn test_quire_guidelines_lint_runs_on_body_edit (): bool = let
  val trigger = _template_has_lacks("templates/guidelines-lint-quire.yml", "  pull_request:\n    types: [edited]\n", "pull_request_target")
  val condition = _template_has_lacks("templates/guidelines-lint-quire.yml", "github.event.issue.pull_request || (github.event_name == 'pull_request' && github.event.changes.body))\n", "github.event.issue.pull_request)\n")
  val group = _template_has_lacks("templates/guidelines-lint-quire.yml", "'pull' }}-${{ github.event.issue.number || github.event.pull_request.number }}\n", "'pull' }}-${{ github.event.issue.number }}\n")
  val script = _template_has_lacks("templates/guidelines-lint-quire.yml", " # @@COMMENT@@\n        with:\n          ref: ${{ github.event.repository.default_branch }}\n", "github.event.pull_request.head")
  val waits = _template_has_lacks("templates/guidelines-lint-quire.yml", "      cancel-in-progress: ${{ github.event_name != 'issue_comment' }}\n", "cancel-in-progress: true")
in trigger && condition && group && script && waits end

(* Quire's check.yml with the e2e-setup calls of quire#1152 (quire#1257) on the matrix-jobs form of quire's main: neither
   call has `playwright-minimum`, and today's form (check-quire-matrix-jobs-before-e2e-tool-built.yml) still has it, kept
   for one cycle and removed by bats-lang/repository-prototype#770 (p2) *)
fn test_quire_check_matrix_jobs_e2e_tool_built_has_no_playwright_minimum (): bool = let
  val new_form = _template_has_lacks("templates/check-quire-matrix-jobs-e2e-tool-built.yml", "is gen-pwa test's own floor (keyword: the fake clock)", "playwright-minimum")
  val old_form = _template_has_lacks("templates/check-quire-matrix-jobs-before-e2e-tool-built.yml", "playwright-minimum: \"1.58\"", "is gen-pwa test's own floor")
in new_form && old_form end

(* Quire#1257's form and today's form of quire's main each pass by their own template's name *)
fn test_quire_check_matrix_jobs_e2e_tool_built_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-matrix-jobs-e2e-tool-built-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "tool-built")
  val () = _fill(dir, "tool-built", "check.yml", "templates/check-quire-matrix-jobs-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "matrix-jobs")
  val () = _fill(dir, "matrix-jobs", "check.yml", "templates/check-quire-matrix-jobs-before-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "tool-built")
  val () = _commit(dir, "matrix-jobs")
  val () = _names(dir, "tool-built\nmatrix-jobs\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-matrix-jobs-e2e-tool-built.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-matrix-jobs-before-e2e-tool-built.yml", "2 passed by a template", "::error") end

(* The nearest refused input for quire#1257: one byte of the second e2e-setup call changed (offset 29528, the `s` of `stall-tools`) is not canonical *)
fn test_quire_check_matrix_jobs_e2e_tool_built_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-matrix-jobs-e2e-tool-built-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-matrix-jobs-e2e-tool-built.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 29528)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's check.yml once its three uploads the later jobs need call the artifact-upload action (bats-lang/quire#1397,
   bats-lang/repository-prototype#1006, keyword: artifact upload): no same-name upload again, and each consumer takes the
   name the action's output gives *)
fn test_quire_check_artifact_upload_calls_the_action (): bool = let
  val new_form = _template_has_lacks("templates/check-quire-artifact-upload.yml", "uses: bats-lang/repository-prototype/.github/actions/artifact-upload@@@COMMIT@@ # @@COMMENT@@\n        with:\n          name: quire-android", "overwrite: true")
  val consumer = _template_has_lacks("templates/check-quire-artifact-upload.yml", "artifact: ${{ needs.build.outputs.android_artifact }}", "artifact: quire-android")
in new_form && consumer end

(* The form that calls the action passes by its own template's name *)
fn test_quire_check_artifact_upload_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-artifact-upload-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "artifact-upload")
  val () = _fill(dir, "artifact-upload", "check.yml", "templates/check-quire-artifact-upload.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "artifact-upload")
  val () = _names(dir, "artifact-upload\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-artifact-upload.yml", "1 passed by a template", "", "::error") end

(* The nearest refused input: one byte of the form that calls the action changed (offset 10029, the `u` of `upload` in the
   first artifact-upload line, template line 206) is not canonical *)
fn test_quire_check_artifact_upload_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-artifact-upload-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-artifact-upload.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 10029)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's relock.yml that lists the action's pin in workflow-pins (bats-lang/repository-prototype#1006) passes by its own name *)
fn test_quire_relock_artifact_upload_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-relock-artifact-upload-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "relock.yml", "templates/relock-quire-artifact-upload.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "17", ~1)
  val () = _commit(dir, "new-form")
  val () = _names(dir, "new-form\n")
in _judge(dir, 0, ".github/workflows/relock.yml: pass, equal to the template relock-quire-artifact-upload.yml", "0 not canonical", "", "::error") end

(* The nearest refused input: the relock form with one byte of the action's workflow-pins line changed (offset 1767, the `u`
   of `upload`, template line 38) is neither form *)
fn test_quire_relock_artifact_upload_line_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-relock-artifact-upload-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "relock.yml", "templates/relock-quire-artifact-upload.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "17", 1767)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/relock.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's two new forms in one repository pass the file audit and bats check-pins --discover: the relock lists the pin of
   the action check.yml calls *)
fn test_quire_artifact_upload_check_and_relock_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-artifact-upload-adopter"
  val () = _fresh(dir)
  val () = _plant(dir, "adopter")
  val () = _fill(dir, "adopter", "check.yml", "templates/check-quire-artifact-upload.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _fill(dir, "adopter", "relock.yml", "templates/relock-quire-artifact-upload.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "17", ~1)
  val () = _commit(dir, "adopter")
  val () = _names(dir, "adopter\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-artifact-upload.yml", ".github/workflows/relock.yml: pass, equal to the template relock-quire-artifact-upload.yml", "0 repository errors", "::error") end

(* ... but beside a relock of quire that lists no such pin (relock-quire.yml, quire#728's form), check-pins fails: the daily relock would never move it *)
fn test_quire_artifact_upload_check_with_old_relock_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-artifact-upload-old-relock"
  val () = _fresh(dir)
  val () = _plant(dir, "adopter")
  val () = _fill(dir, "adopter", "check.yml", "templates/check-quire-artifact-upload.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _fill(dir, "adopter", "relock.yml", "templates/relock-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "17", ~1)
  val () = _commit(dir, "adopter")
  val () = _names(dir, "adopter\n")
in _judge(dir, 1, "::error title=pin audit::adopter: bats check-pins --discover failed",
     "uses 'bats-lang/repository-prototype/.github/actions/artifact-upload' is pinned by commit and is in no workflow-pins list of the relock caller (relock.yml): the daily relock never moves it",
     "1 repository errors", "check.yml: not canonical") end

(* Quire's check.yml once its two e2e-setup calls pass no `playwright-minimum` (bats-lang/quire#1257, quire#1152): the least
   Playwright the suite may run on is gen-pwa test's own floor, and `stall-tools` stays. The form of quire's main
   (check-quire-artifact-upload.yml) still has the input, kept for one cycle and removed by
   bats-lang/repository-prototype#1013 (p2) *)
fn test_quire_check_no_playwright_minimum_has_no_floor_input (): bool = let
  val new_form = _template_has_lacks("templates/check-quire-no-playwright-minimum.yml", "is gen-pwa test's own floor (keyword: the fake clock)", "playwright-minimum")
  val kept = _template_has_lacks("templates/check-quire-no-playwright-minimum.yml", "        with:\n          stall-tools: \"true\"\n", "1.58\"")
  val old_form = _template_has_lacks("templates/check-quire-artifact-upload.yml", "playwright-minimum: \"1.58\"", "is gen-pwa test's own floor")
in new_form && kept && old_form end

(* Quire#1257's form, the form of quire's main, and quire#1408's form (check-quire-queue-memo-one-job.yml, repository-prototype#1031:
   the commit the merge queue passed takes every group's memo in one static job, keyword: queue memo) each pass by their own
   template's name; quire#1408's form is the form of quire's main with its 44 lines changed and no pin line added *)
fn test_quire_check_no_playwright_minimum_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-no-playwright-minimum-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "no-minimum")
  val () = _fill(dir, "no-minimum", "check.yml", "templates/check-quire-no-playwright-minimum.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "artifact-upload")
  val () = _fill(dir, "artifact-upload", "check.yml", "templates/check-quire-artifact-upload.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "queue-memo")
  val () = _fill(dir, "queue-memo", "check.yml", "templates/check-quire-queue-memo-one-job.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "no-minimum")
  val () = _commit(dir, "artifact-upload")
  val () = _commit(dir, "queue-memo")
  val () = _names(dir, "no-minimum\nartifact-upload\nqueue-memo\n")
  val new_form = _template_has_lacks("templates/check-quire-queue-memo-one-job.yml", "- name: Take the queue's memos\n", "- name: Take the queue's memo\n")
  val one_job = _template_has_lacks("templates/check-quire-queue-memo-one-job.yml", "          pattern: static-memo-*\n", "          name: static-memo-${{ matrix.group }}\n          path: ${{ runner.temp }}/quire-static/memo\n")
  val judged = _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-no-playwright-minimum.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-artifact-upload.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-queue-memo-one-job.yml", "::error")
in new_form && one_job && judged end

(* The nearest refused input for quire#1257: one byte of the second e2e-setup call changed (offset 28280, the `s` of `stall-tools`,
   template line 600) is not canonical *)
fn test_quire_check_no_playwright_minimum_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-no-playwright-minimum-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-no-playwright-minimum.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 28280)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's check.yml once the Android smoke test's shared book is a committed test input copied into place, not made by
   e2e/make-smoke-share.js (bats-lang/quire#1343). The form of quire's main (check-quire-no-playwright-minimum.yml)
   runs the program, kept for one cycle and removed by an entry of bats-lang/repository-prototype#770 (p2) *)
fn test_quire_check_smoke_share_committed_is_copied (): bool = let
  val new_form = _template_has_lacks("templates/check-quire-smoke-share-committed.yml", "- name: Copy the book to share\n        run: cp e2e/smoke-share.epub dist/android/smoke-share.epub\n", "make-smoke-share.js")
  val old_form = _template_has_lacks("templates/check-quire-no-playwright-minimum.yml", "- name: Make the book to share\n        run: node e2e/make-smoke-share.js dist/android/smoke-share.epub\n", "cp e2e/smoke-share.epub")
in new_form && old_form end

(* Quire#1343's form and the form of quire's main each pass by their own template's name *)
fn test_quire_check_smoke_share_committed_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-smoke-share-committed-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "committed")
  val () = _fill(dir, "committed", "check.yml", "templates/check-quire-smoke-share-committed.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "no-minimum")
  val () = _fill(dir, "no-minimum", "check.yml", "templates/check-quire-no-playwright-minimum.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "committed")
  val () = _commit(dir, "no-minimum")
  val () = _names(dir, "committed\nno-minimum\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-smoke-share-committed.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-no-playwright-minimum.yml", "2 passed by a template", "::error") end

(* The nearest refused input for quire#1343: one byte of the new step changed (offset 14770, the `c` of `cp` in its run line,
   template line 305) is not canonical *)
fn test_quire_check_smoke_share_committed_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-smoke-share-committed-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-smoke-share-committed.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 14770)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's check.yml in the one-line comment form of quire#728 (quire#1188): the new form and the form before it (check-quire-before-comments-stripped.yml, kept for one cycle) each pass by their own template's name; removed by bats-lang/repository-prototype#912 (p2) *)
fn test_quire_check_comments_stripped_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-comments-stripped-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "check.yml", "templates/check-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "check.yml", "templates/check-quire-before-comments-stripped.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nold-form\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-before-comments-stripped.yml", "", "::error") end

(* The old form check-quire-before-comments-stripped.yml, kept for one cycle, with one byte changed (offset 5, the space after `name:` on the first line, so `name:~check`) is not canonical; the same refusal for the new form check-quire.yml is test_quire_check_one_byte_changed_fails *)
fn test_quire_check_before_comments_stripped_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-comments-stripped-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-before-comments-stripped.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's check.yml, deploy.yml and mutation.yml as they were before quire#728 (comments stripped) are kept for one cycle: each old form passes by its own template's name, beside the new form *)
fn test_quire_comment_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-comment-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "check.yml", "templates/check-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "check.yml", "templates/check-quire-before-comments.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _fill(dir, "old-form", "deploy.yml", "templates/deploy-quire-before-comments.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _fill(dir, "old-form", "mutation.yml", "templates/mutation-quire-before-comments.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nold-form\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-before-comments.yml", ".github/workflows/deploy.yml: pass, equal to the template deploy-quire-before-comments.yml", "::error") end

(* Quire's mutation.yml with the issue title of the run (quire#1204, quire#1242) and the form before it, kept beside it for one cycle (bats-lang/repository-prototype#744), both pass, each by its own template's name; the form with the comments is the one quire's main will have *)
fn test_quire_mutation_issue_title_both_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-mutation-issue-title-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "mutation.yml", "templates/mutation-quire-before-comments.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _plant(dir, "stripped")
  val () = _fill(dir, "stripped", "mutation.yml", "templates/mutation-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "mutation.yml", "templates/mutation-quire-before-issue-title.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "stripped")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nstripped\nold-form\n")
in _judge(dir, 0, ".github/workflows/mutation.yml: pass, equal to the template mutation-quire-before-comments.yml", ".github/workflows/mutation.yml: pass, equal to the template mutation-quire.yml", ".github/workflows/mutation.yml: pass, equal to the template mutation-quire-before-issue-title.yml", "::error") end

(* The nearest refused input for the form before the issue title: one byte changed inside the file is not canonical *)
fn test_quire_mutation_before_issue_title_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-mutation-issue-title-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "mutation.yml", "templates/mutation-quire-before-issue-title.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/mutation.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's mutation.yml whose groups step is one ci-groups call (quire#1203, quire#1244) and the form before it, quire's main once quire#1242 has merged (the issue title of the run), kept beside it for one cycle (bats-lang/repository-prototype#746), both pass, each by its own template's name *)
fn test_quire_mutation_groups_both_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-mutation-groups-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "mutation.yml", "templates/mutation-quire-before-comments.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _plant(dir, "stripped")
  val () = _fill(dir, "stripped", "mutation.yml", "templates/mutation-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "mutation.yml", "templates/mutation-quire-before-mutation-groups.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "stripped")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nstripped\nold-form\n")
in _judge(dir, 0, ".github/workflows/mutation.yml: pass, equal to the template mutation-quire-before-comments.yml", ".github/workflows/mutation.yml: pass, equal to the template mutation-quire.yml", ".github/workflows/mutation.yml: pass, equal to the template mutation-quire-before-mutation-groups.yml", "::error") end

(* The nearest refused input for the form before the groups call: one byte changed inside the file is not canonical *)
fn test_quire_mutation_before_mutation_groups_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-mutation-groups-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "mutation.yml", "templates/mutation-quire-before-mutation-groups.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/mutation.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's mutation.yml whose check runs under the job watch and is uploaded every 10 minutes (quire#1361, keyword there: job watch) and the form before it, quire's main, kept beside it for one cycle by the overlap rule, both pass, each by its own template's name *)
fn test_quire_mutation_job_watch_both_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-mutation-job-watch-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "mutation.yml", "templates/mutation-quire-before-comments.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _plant(dir, "stripped")
  val () = _fill(dir, "stripped", "mutation.yml", "templates/mutation-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "mutation.yml", "templates/mutation-quire-before-job-watch.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "stripped")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nstripped\nold-form\n")
in _judge(dir, 0, ".github/workflows/mutation.yml: pass, equal to the template mutation-quire-before-comments.yml", ".github/workflows/mutation.yml: pass, equal to the template mutation-quire.yml", ".github/workflows/mutation.yml: pass, equal to the template mutation-quire-before-job-watch.yml", "::error") end

(* The nearest refused input for the form before the job watch: one byte changed inside the file is not canonical *)
fn test_quire_mutation_before_job_watch_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-mutation-job-watch-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "mutation.yml", "templates/mutation-quire-before-job-watch.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/mutation.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's mutation.yml with its matrix capped at 4 jobs at once (quire#1475, max-parallel), quire's main (its comments stripped, passed by its allowlisted hash) plus the two cap lines, passes by its template's name, and the form before job watch passes beside it, each by its own template's name *)
fn test_quire_mutation_max_parallel_both_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-mutation-max-parallel-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "mutation.yml", "templates/mutation-quire-max-parallel-before-job-watch.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "mutation.yml", "templates/mutation-quire-before-job-watch.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nold-form\n")
in _judge(dir, 0, ".github/workflows/mutation.yml: pass, equal to the template mutation-quire-max-parallel-before-job-watch.yml", ".github/workflows/mutation.yml: pass, equal to the template mutation-quire-before-job-watch.yml", "", "::error") end

(* The nearest refused input for the capped form: one byte changed inside the file is not canonical *)
fn test_quire_mutation_max_parallel_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-mutation-max-parallel-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "mutation.yml", "templates/mutation-quire-max-parallel-before-job-watch.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/mutation.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The form of quire's check.yml with the check-ready job (quire#1232) and the form before it, kept beside it for one cycle, both pass, each by its own template's name *)
fn test_quire_check_ready_both_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-ready-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "check.yml", "templates/check-quire-before-comments.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "check.yml", "templates/check-quire-before-check-ready.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nold-form\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-before-comments.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-before-check-ready.yml", "0 not canonical", "::error") end

(* The nearest refused input for the form before check-ready: one byte changed inside `check` is not canonical *)
fn test_quire_check_before_check_ready_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-ready-old-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-before-check-ready.yml", "89abcdef0123456789abcdef0123456789abcdef", "pwa main 89abcde", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Bats's check.yml (repository-prototype#667) is a template, not an allowlisted hash: the relock moves its check-aggregate pin, so its bytes change at every move. It passes with two different sets of pins *)
fn test_bats_check_passes_with_any_pins (): bool = let
  val dir = "build/pin-audit-tests/bats-check"
  val () = _fresh(dir)
  val () = _plant(dir, "before")
  val () = _fill(dir, "before", "check.yml", "templates/check-bats.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1)
  val () = _plant(dir, "after")
  val () = _fill(dir, "after", "check.yml", "templates/check-bats.yml", "0123456789abcdef0123456789abcdef01234567", "v2.3.4", "7", ~1)
  val () = _commit(dir, "before")
  val () = _commit(dir, "after")
  val () = _names(dir, "after\nbefore\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-bats.yml", "0 not canonical", "", "::error") end

(* The nearest refused input: bats's check.yml with one byte of a non-pin line changed (offset 5 of the template, inside `check`) is not canonical *)
fn test_bats_check_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/bats-check-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-bats.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Quire's sync-identity.yml (repository-prototype#931, quire#1323) is a template, not an allowlisted hash: the relock moves its bats setup pin, so its bytes change at every move. It passes with two different pins *)
fn test_quire_sync_identity_passes_with_any_pins (): bool = let
  val dir = "build/pin-audit-tests/quire-sync-identity"
  val () = _fresh(dir)
  val () = _plant(dir, "before")
  val () = _fill(dir, "before", "sync-identity.yml", "templates/sync-identity.yml", "0d4aa568e809d001aff8c521b71ffe7f02de5f05", "bats main 0d4aa56", "7", ~1)
  val () = _plant(dir, "after")
  val () = _fill(dir, "after", "sync-identity.yml", "templates/sync-identity.yml", "f1ab9265d223273e7514c5abf3ece30b50bab88f", "bats main f1ab926", "7", ~1)
  val () = _commit(dir, "before")
  val () = _commit(dir, "after")
  val () = _names(dir, "after\nbefore\n")
in _judge(dir, 0, ".github/workflows/sync-identity.yml: pass, equal to the template sync-identity.yml", "0 not canonical", "", "::error") end

(* The nearest refused input: quire's sync-identity.yml with one byte of a non-pin line changed (offset 5 of the template, in its first comment line) is not canonical *)
fn test_quire_sync_identity_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-sync-identity-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "sync-identity.yml", "templates/sync-identity.yml", "f1ab9265d223273e7514c5abf3ece30b50bab88f", "bats main f1ab926", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/sync-identity.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The new form of bats's check.yml (repository-prototype#786: the `affected` job runs dorny/paths-filter, bats#597) and the old form kept beside it for one cycle both pass, each by its own template's name *)
fn test_bats_check_affected_step_both_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/bats-check-affected-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "check.yml", "templates/check-bats.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "check.yml", "templates/check-bats-before-affected-step.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nold-form\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-bats.yml", ".github/workflows/check.yml: pass, equal to the template check-bats-before-affected-step.yml", "0 not canonical", "::error") end

(* The nearest refused input for the form before the paths-filter step: one byte changed inside `check` is not canonical *)
fn test_bats_check_before_affected_step_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/bats-check-affected-old-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-bats-before-affected-step.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The new form of bats's check.yml (repository-prototype#925: a concurrency group that cancels a superseded pull_request head, bats#722) and the old form kept beside it for one cycle both pass, each by its own template's name *)
fn test_bats_check_concurrency_both_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/bats-check-concurrency-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "check.yml", "templates/check-bats.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "check.yml", "templates/check-bats-before-concurrency.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nold-form\n")
  val has_group = _file_judge(dir, "planted/new-form.git/.github/workflows/check.yml", "cancel-in-progress: ${{ github.event_name == 'pull_request' }}", "")
  val old_has_none = _file_judge(dir, "planted/old-form.git/.github/workflows/check.yml", "", "concurrency:")
  val judged = _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-bats.yml", ".github/workflows/check.yml: pass, equal to the template check-bats-before-concurrency.yml", "0 not canonical", "::error")
in has_group && old_has_none && judged end

(* The nearest refused input for the form before the concurrency group: one byte changed inside `check` is not canonical *)
fn test_bats_check_before_concurrency_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/bats-check-concurrency-old-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-bats-before-concurrency.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* Bats's check.yml has the steps that build and run the dependency-tests test (repository-prototype#945, bats#726) and passes; its old form without them was dropped once no check.yml of bats had it (#951) *)
fn test_bats_check_dependency_tests_steps_pass (): bool = let
  val dir = "build/pin-audit-tests/bats-check-dependency-tests"
  val () = _fresh(dir)
  val () = _plant(dir, "steps")
  val () = _fill(dir, "steps", "check.yml", "templates/check-bats.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1)
  val () = _commit(dir, "steps")
  val () = _names(dir, "steps\n")
  val has_steps = _file_judge(dir, "planted/steps.git/.github/workflows/check.yml", "run: dist/debug/dependency_tests ${{ github.workspace }}/dist/debug/bats ~/repository", "")
  val has_path = _file_judge(dir, "planted/steps.git/.github/workflows/check.yml", "            tests/dependency-tests/work", "")
  val judged = _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-bats.yml", "0 not canonical", "", "::error")
in has_steps && has_path && judged end

(* The nearest refused input for the dependency-tests steps: one byte changed inside the run line (offset 10390 of the template, the `_` of `dependency_tests`, so `dependency~tests`) is not canonical *)
fn test_bats_check_dependency_tests_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/bats-check-dependency-tests-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-bats.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", 10390)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
  val changed_there = _file_judge(dir, "planted/changed.git/.github/workflows/check.yml", "run: dist/debug/dependency~tests ${{ github.workspace }}", "")
  val judged = _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal")
in changed_there && judged end

(* Bats's check.yml (repository-prototype#959: the build job restores and saves patsopt's C through BATS_CACHE_DIR, bats#725) passes with its cache env and key; the form before it was dropped by repository-prototype#963 *)
fn test_bats_check_patsopt_cache_passes (): bool = let
  val dir = "build/pin-audit-tests/bats-check-patsopt-cache"
  val () = _fresh(dir)
  val () = _plant(dir, "cached")
  val () = _fill(dir, "cached", "check.yml", "templates/check-bats.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1)
  val () = _commit(dir, "cached")
  val () = _names(dir, "cached\n")
  val has_env = _file_judge(dir, "planted/cached.git/.github/workflows/check.yml", "BATS_CACHE_DIR: /home/runner/bats-cache", "")
  val has_key = _file_judge(dir, "planted/cached.git/.github/workflows/check.yml", "key: bats-patsopt-c@${{ github.sha }}", "")
  val judged = _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-bats.yml", "0 not canonical", "", "::error")
in has_env && has_key && judged end

(* The nearest refused input for the patsopt cache: one byte of its key changed (offset 7841 of the template, the `b` of `bats-patsopt-c`) is not canonical *)
fn test_bats_check_patsopt_cache_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/bats-check-patsopt-cache-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-bats.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", 7841)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
  val changed_key = _file_judge(dir, "planted/changed.git/.github/workflows/check.yml", "key: ~ats-patsopt-c@${{ github.sha }}", "key: bats-patsopt-c@")
  val judged = _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal")
in changed_key && judged end

(* The new form of bats's check.yml (repository-prototype#784: the seed steps call `bats _bootstrap`, bats#665) and the old form kept beside it for one cycle (scripts/bootstrap-c.sh) both pass, each by its own template's name; so do the forms
   of repository-prototype#1108 (the steps of bats's test driver, bats#760): the new form has them, the form before them (`_bootstrap`, no driver) has
   none, and the form of the driver before `bats _bootstrap` has them beside scripts/bootstrap-c.sh. The form before them is the form before
   #1077 too (both changed the same check-bats.yml), so it is the one template check-bats-before-record-commit-false.yml (#1143); so do the forms
   of repository-prototype#1137 (the steps of bats's seed-reach test, bats#756): the new form and the form of the seed-reach test before `bats _bootstrap`
   have them, the form before them has none *)
fn test_bats_check_bootstrap_command_both_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/bats-check-bootstrap-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "check.yml", "templates/check-bats.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "check.yml", "templates/check-bats-before-bootstrap-command.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1)
  val () = _plant(dir, "no-driver-form")
  val () = _fill(dir, "no-driver-form", "check.yml", "templates/check-bats-before-record-commit-false.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1)
  val () = _plant(dir, "driver-script-form")
  val () = _fill(dir, "driver-script-form", "check.yml", "templates/check-bats-test-driver-before-bootstrap-command.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1)
  val () = _plant(dir, "no-seed-reach-form")
  val () = _fill(dir, "no-seed-reach-form", "check.yml", "templates/check-bats-before-seed-reach.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1)
  val () = _plant(dir, "seed-reach-script-form")
  val () = _fill(dir, "seed-reach-script-form", "check.yml", "templates/check-bats-seed-reach-before-bootstrap-command.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _commit(dir, "no-driver-form")
  val () = _commit(dir, "driver-script-form")
  val () = _commit(dir, "no-seed-reach-form")
  val () = _commit(dir, "seed-reach-script-form")
  val () = _names(dir, "new-form\nold-form\nno-driver-form\ndriver-script-form\nno-seed-reach-form\nseed-reach-script-form\n")
  val new_has_driver = _file_judge(dir, "planted/new-form.git/.github/workflows/check.yml", "run: ~/bats-bin/bats test --repository ~/repository", "scripts/bootstrap-c.sh")
  val no_driver = _file_judge(dir, "planted/no-driver-form.git/.github/workflows/check.yml", "dist/debug/bats _bootstrap", "tests/driver")
  val script_has_driver = _file_judge(dir, "planted/driver-script-form.git/.github/workflows/check.yml", "working-directory: tests/driver", "dist/debug/bats _bootstrap")
  val script_has_script = _file_judge(dir, "planted/driver-script-form.git/.github/workflows/check.yml", "scripts/bootstrap-c.sh", "")
  val new_has_seed_reach = _file_judge(dir, "planted/new-form.git/.github/workflows/check.yml", "run: dist/debug/seed_reach ${{ github.workspace }}/dist/debug/bats", "scripts/bootstrap-c.sh")
  val new_keeps_seed_reach_work = _file_judge(dir, "planted/new-form.git/.github/workflows/check.yml", "            tests/seed-reach/work\n", "")
  val no_seed_reach = _file_judge(dir, "planted/no-seed-reach-form.git/.github/workflows/check.yml", "working-directory: tests/driver", "seed-reach")
  val script_has_seed_reach = _file_judge(dir, "planted/seed-reach-script-form.git/.github/workflows/check.yml", "run: dist/debug/seed_reach ${{ github.workspace }}/dist/debug/bats", "dist/debug/bats _bootstrap")
  val script_keeps_seed_reach_work = _file_judge(dir, "planted/seed-reach-script-form.git/.github/workflows/check.yml", "            tests/seed-reach/work\n", "tests/driver")
  val judged = _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-bats.yml", ".github/workflows/check.yml: pass, equal to the template check-bats-before-bootstrap-command.yml", "0 not canonical", "::error")
  (* A second run of the audit clones again, so the first run's clones go *)
  val _ = run_ok("rm", args3(arg_text("-rf"), arg_text("--"), join_text2(dir, "/audit-clones")))
  val judged_driver = _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-bats-before-record-commit-false.yml", ".github/workflows/check.yml: pass, equal to the template check-bats-test-driver-before-bootstrap-command.yml", "0 not canonical", "::error")
  val _ = run_ok("rm", args3(arg_text("-rf"), arg_text("--"), join_text2(dir, "/audit-clones")))
  val judged_seed_reach = _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-bats-before-seed-reach.yml", ".github/workflows/check.yml: pass, equal to the template check-bats-seed-reach-before-bootstrap-command.yml", "0 not canonical", "::error")
in new_has_driver && no_driver && script_has_driver && script_has_script && new_has_seed_reach && new_keeps_seed_reach_work && no_seed_reach
   && script_has_seed_reach && script_keeps_seed_reach_work && judged && judged_driver && judged_seed_reach end

(* The nearest refused input for the form before `bats _bootstrap`: one byte changed inside `check` is not canonical *)
fn test_bats_check_before_bootstrap_command_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/bats-check-bootstrap-old-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-bats-before-bootstrap-command.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The new form of bats's check.yml (repository-prototype#1077: the job setup-action sets up a directory that is not a git checkout with record-commit 'false', bats#752) and the old form kept beside it for one cycle both pass, each by its own template's name; so does bats#752's own form, the record-commit steps on the form before `bats _bootstrap` (scripts/bootstrap-c.sh), which bats's main still has *)
fn test_bats_check_record_commit_false_both_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/bats-check-record-commit-false-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "check.yml", "templates/check-bats.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "check.yml", "templates/check-bats-before-record-commit-false.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1)
  val () = _plant(dir, "script-form")
  val () = _fill(dir, "script-form", "check.yml", "templates/check-bats-record-commit-false-before-bootstrap-command.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _commit(dir, "script-form")
  val () = _names(dir, "new-form\nold-form\nscript-form\n")
  val has_step = _file_judge(dir, "planted/new-form.git/.github/workflows/check.yml", "- name: Set up bats in a directory that is not a checkout", "")
  val has_input = _file_judge(dir, "planted/new-form.git/.github/workflows/check.yml", "          record-commit: 'false'", "")
  val old_has_none = _file_judge(dir, "planted/old-form.git/.github/workflows/check.yml", "", "Set up bats in a directory that is not a checkout")
  val script_has_step = _file_judge(dir, "planted/script-form.git/.github/workflows/check.yml", "- name: Set up bats in a directory that is not a checkout", "bats _bootstrap")
  val judged = _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-bats.yml", ".github/workflows/check.yml: pass, equal to the template check-bats-before-record-commit-false.yml", ".github/workflows/check.yml: pass, equal to the template check-bats-record-commit-false-before-bootstrap-command.yml", "::error")
in has_step && has_input && old_has_none && script_has_step && judged end

(* pwa's screen-readers.yml and screen-readers-scratch.yml (repository-prototype#801, pwa#229) are templates: the reusable workflow passes with two different sets of action pins, and the scratch caller, which has no pin, passes as it is *)
fn test_pwa_screen_readers_pass_with_any_pins (): bool = let
  val dir = "build/pin-audit-tests/pwa-screen-readers"
  val () = _fresh(dir)
  val () = _plant(dir, "before")
  val () = _fill(dir, "before", "screen-readers.yml", "templates/screen-readers.yml", "89abcdef0123456789abcdef0123456789abcdef", "v7.0.1", "7", ~1)
  val () = _fill(dir, "before", "screen-readers-scratch.yml", "templates/screen-readers-scratch.yml", "89abcdef0123456789abcdef0123456789abcdef", "v7.0.1", "7", ~1)
  val () = _plant(dir, "after")
  val () = _fill(dir, "after", "screen-readers.yml", "templates/screen-readers.yml", "0123456789abcdef0123456789abcdef01234567", "v8.0.0", "7", ~1)
  val () = _commit(dir, "before")
  val () = _commit(dir, "after")
  val () = _names(dir, "after\nbefore\n")
in _judge(dir, 0, ".github/workflows/screen-readers.yml: pass, equal to the template screen-readers.yml", ".github/workflows/screen-readers-scratch.yml: pass, equal to the template screen-readers-scratch.yml", "0 not canonical", "::error") end

(* The nearest refused input: pwa's screen-readers.yml with one byte of a non-pin line changed (offset 1811 of the template, inside `name: screen-readers`) is not canonical *)
fn test_pwa_screen_readers_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/pwa-screen-readers-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "screen-readers.yml", "templates/screen-readers.yml", "89abcdef0123456789abcdef0123456789abcdef", "v7.0.1", "7", 1811)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/screen-readers.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The nearest refused input: pwa's screen-readers-scratch.yml with one byte changed (offset 247 of the template, inside `name: screen-readers-scratch`) is not canonical *)
fn test_pwa_screen_readers_scratch_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/pwa-screen-readers-scratch-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "screen-readers-scratch.yml", "templates/screen-readers-scratch.yml", "89abcdef0123456789abcdef0123456789abcdef", "v7.0.1", "7", 247)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/screen-readers-scratch.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The old forms of the library and the compiler's relock callers (repository-prototype#605: before the canonical-files-check.yml pin and its tools-ref copy) stay beside the new ones for one cycle, each by its own template's name *)
fn test_library_and_regenerating_relock_before_canonical_files_pass (): bool = let
  val dir = "build/pin-audit-tests/before-canonical-files-a"
  val () = _fresh(dir)
  val () = _plant(dir, "library")
  val () = _fill(dir, "library", "relock.yml", "templates/relock-before-canonical-files.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1)
  val () = _plant(dir, "regenerate")
  val () = _fill(dir, "regenerate", "relock.yml", "templates/relock-regenerate-before-canonical-files.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "41", ~1)
  val () = _commit(dir, "library")
  val () = _commit(dir, "regenerate")
  val () = _names(dir, "library\nregenerate\n")
in _judge(dir, 0, ".github/workflows/relock.yml: pass, equal to the template relock-before-canonical-files.yml", ".github/workflows/relock.yml: pass, equal to the template relock-regenerate-before-canonical-files.yml", "0 not canonical", "::error") end

(* The same for pwa's repin caller and quire's (repository-prototype#605) *)
fn test_repinning_and_quire_relock_before_canonical_files_pass (): bool = let
  val dir = "build/pin-audit-tests/before-canonical-files-b"
  val () = _fresh(dir)
  val () = _plant(dir, "repin")
  val () = _fill(dir, "repin", "relock.yml", "templates/relock-repin-before-canonical-files.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "13", ~1)
  val () = _plant(dir, "quire")
  val () = _fill(dir, "quire", "relock.yml", "templates/relock-quire-before-canonical-files.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "17", ~1)
  val () = _commit(dir, "repin")
  val () = _commit(dir, "quire")
  val () = _names(dir, "quire\nrepin\n")
in _judge(dir, 0, ".github/workflows/relock.yml: pass, equal to the template relock-repin-before-canonical-files.yml", ".github/workflows/relock.yml: pass, equal to the template relock-quire-before-canonical-files.yml", "0 not canonical", "::error") end

(* The nearest refused input: the new library form with one byte of the canonical-files-check.yml line changed (offset 851 of the template, inside `bats-lang`) is neither form *)
fn test_library_relock_canonical_files_line_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/canonical-files-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "relock.yml", "templates/relock.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", 851)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/relock.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* A repository with the library relock caller and the recheck caller, each from its template, passes the file audit and
   bats check-pins --discover: the relock caller lists the recheck's pin in workflow-pins (repository-prototype#974, keyword: relock recheck pin) *)
fn test_library_relock_with_recheck_caller_passes (): bool = let
  val dir = "build/pin-audit-tests/relock-recheck-caller"
  val () = _fresh(dir)
  val () = _plant(dir, "adopter")
  val () = _fill(dir, "adopter", "relock.yml", "templates/relock.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1)
  val () = _fill(dir, "adopter", "canonical-files-recheck.yml", "templates/canonical-files-recheck.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1)
  val () = _commit(dir, "adopter")
  val () = _names(dir, "adopter\n")
in _judge(dir, 0, ".github/workflows/relock.yml: pass, equal to the template relock.yml", ".github/workflows/canonical-files-recheck.yml: pass, equal to the template canonical-files-recheck.yml", "0 repository errors", "::error") end

(* The old form of the library relock caller (repository-prototype#974: before the recheck's pin and its tools-ref copy) stays beside the new one for one cycle and passes by its own name *)
fn test_library_relock_before_canonical_files_recheck_passes (): bool = let
  val dir = "build/pin-audit-tests/before-canonical-files-recheck"
  val () = _fresh(dir)
  val () = _plant(dir, "library")
  val () = _fill(dir, "library", "relock.yml", "templates/relock-before-canonical-files-recheck.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1)
  val () = _commit(dir, "library")
  val () = _names(dir, "library\n")
in _judge(dir, 0, ".github/workflows/relock.yml: pass, equal to the template relock-before-canonical-files-recheck.yml", "0 not canonical", "0 repository errors", "::error") end

(* ... but beside the recheck caller the old form fails bats check-pins --discover with quire#1368's line: the relock never moves that pin *)
fn test_library_relock_before_canonical_files_recheck_with_recheck_caller_fails (): bool = let
  val dir = "build/pin-audit-tests/before-canonical-files-recheck-adopted"
  val () = _fresh(dir)
  val () = _plant(dir, "adopter")
  val () = _fill(dir, "adopter", "relock.yml", "templates/relock-before-canonical-files-recheck.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1)
  val () = _fill(dir, "adopter", "canonical-files-recheck.yml", "templates/canonical-files-recheck.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1)
  val () = _commit(dir, "adopter")
  val () = _names(dir, "adopter\n")
in _judge(dir, 1, "::error title=pin audit::adopter: bats check-pins --discover failed",
     "uses 'bats-lang/repository-prototype/.github/workflows/canonical-files-recheck.yml' is pinned by commit and is in no workflow-pins list of the relock caller (relock.yml): the daily relock never moves it",
     "1 repository errors", "relock.yml: not canonical") end

(* The nearest refused input: the new library form with one byte of the recheck's workflow-pins line changed (offset 935 of the template, inside `bats-lang`) is neither form *)
fn test_library_relock_canonical_files_recheck_line_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/canonical-files-recheck-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "relock.yml", "templates/relock.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", 935)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/relock.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* A planted repository `adopter` whose relock.yml is filled from the relock template at template_path (with its minute, and one byte
   changed at mutate, or ~1 for none), beside the recheck caller filled from its template when with_caller (repository-prototype#971,
   keyword: relock recheck pin) and the supersede caller filled from its template when with_supersede (repository-prototype#994,
   keyword: relock supersede pin) *)
fn _plant_relock_adopter_with {dir_len,template_path_len,minute_len:nat | dir_len < 200; template_path_len < 4096}
  (dir: string dir_len, template_path: string template_path_len, minute: string minute_len, mutate: int, with_caller: bool, with_supersede: bool): void = let
  val () = _fresh(dir)
  val () = _plant(dir, "adopter")
  val () = _fill(dir, "adopter", "relock.yml", template_path, "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", minute, mutate)
  val () = (if with_caller then _fill(dir, "adopter", "canonical-files-recheck.yml", "templates/canonical-files-recheck.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1) else ()): void
  val () = (if with_supersede then _fill(dir, "adopter", "supersede.yml", "templates/supersede.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "7", ~1) else ()): void
  val () = _commit(dir, "adopter")
in _names(dir, "adopter\n") end

(* The same without a supersede caller *)
fn _plant_relock_adopter {dir_len,template_path_len,minute_len:nat | dir_len < 200; template_path_len < 4096}
  (dir: string dir_len, template_path: string template_path_len, minute: string minute_len, mutate: int, with_caller: bool): void =
  _plant_relock_adopter_with(dir, template_path, minute, mutate, with_caller, false)

(* The compiler's relock caller (bats) from its template, beside the recheck caller, passes the file audit and bats check-pins --discover:
   the template lists the recheck's pin in workflow-pins (repository-prototype#971, keyword: relock recheck pin) *)
fn test_regenerating_relock_with_recheck_caller_passes (): bool = let
  val dir = "build/pin-audit-tests/regenerating-relock-recheck-caller"
  val () = _plant_relock_adopter(dir, "templates/relock-regenerate.yml", "41", ~1, true)
in _judge(dir, 0, ".github/workflows/relock.yml: pass, equal to the template relock-regenerate.yml", ".github/workflows/canonical-files-recheck.yml: pass, equal to the template canonical-files-recheck.yml", "0 repository errors", "::error") end

(* The old form of the compiler's relock caller (bats) (repository-prototype#971: before the recheck's pin and its tools-ref copy) stays beside the new one for one cycle and passes by its own name *)
fn test_regenerating_relock_before_canonical_files_recheck_passes (): bool = let
  val dir = "build/pin-audit-tests/regenerating-relock-before-recheck"
  val () = _plant_relock_adopter(dir, "templates/relock-regenerate-before-canonical-files-recheck.yml", "41", ~1, false)
in _judge(dir, 0, ".github/workflows/relock.yml: pass, equal to the template relock-regenerate-before-canonical-files-recheck.yml", "0 not canonical", "0 repository errors", "::error") end

(* ... but beside the recheck caller that old form fails bats check-pins --discover with quire#1368's line: the relock never moves that pin *)
fn test_regenerating_relock_before_canonical_files_recheck_with_recheck_caller_fails (): bool = let
  val dir = "build/pin-audit-tests/regenerating-relock-before-recheck-adopted"
  val () = _plant_relock_adopter(dir, "templates/relock-regenerate-before-canonical-files-recheck.yml", "41", ~1, true)
in _judge(dir, 1, "::error title=pin audit::adopter: bats check-pins --discover failed",
     "uses 'bats-lang/repository-prototype/.github/workflows/canonical-files-recheck.yml' is pinned by commit and is in no workflow-pins list of the relock caller (relock.yml): the daily relock never moves it",
     "1 repository errors", "relock.yml: not canonical") end

(* The nearest refused input: the new form of the compiler's relock caller (bats) with one byte of the recheck's workflow-pins line changed (offset 1538 of the template, inside `bats-lang`) is neither form *)
fn test_regenerating_relock_canonical_files_recheck_line_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/regenerating-relock-recheck-changed"
  val () = _plant_relock_adopter(dir, "templates/relock-regenerate.yml", "41", 1538, false)
in _judge(dir, 1, "::error title=pin audit::adopter: .github/workflows/relock.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The relock caller of pwa from its template, beside the recheck caller, passes the file audit and bats check-pins --discover:
   the template lists the recheck's pin in workflow-pins (repository-prototype#971, keyword: relock recheck pin) *)
fn test_repinning_relock_with_recheck_caller_passes (): bool = let
  val dir = "build/pin-audit-tests/repinning-relock-recheck-caller"
  val () = _plant_relock_adopter(dir, "templates/relock-repin.yml", "13", ~1, true)
in _judge(dir, 0, ".github/workflows/relock.yml: pass, equal to the template relock-repin.yml", ".github/workflows/canonical-files-recheck.yml: pass, equal to the template canonical-files-recheck.yml", "0 repository errors", "::error") end

(* The old form of pwa's relock caller (repository-prototype#971: before the recheck's pin and its tools-ref copy) stays beside the new one for one cycle and passes by its own name *)
fn test_repinning_relock_before_canonical_files_recheck_passes (): bool = let
  val dir = "build/pin-audit-tests/repinning-relock-before-recheck"
  val () = _plant_relock_adopter(dir, "templates/relock-repin-before-canonical-files-recheck.yml", "13", ~1, false)
in _judge(dir, 0, ".github/workflows/relock.yml: pass, equal to the template relock-repin-before-canonical-files-recheck.yml", "0 not canonical", "0 repository errors", "::error") end

(* ... but beside the recheck caller that old form fails bats check-pins --discover with quire#1368's line: the relock never moves that pin *)
fn test_repinning_relock_before_canonical_files_recheck_with_recheck_caller_fails (): bool = let
  val dir = "build/pin-audit-tests/repinning-relock-before-recheck-adopted"
  val () = _plant_relock_adopter(dir, "templates/relock-repin-before-canonical-files-recheck.yml", "13", ~1, true)
in _judge(dir, 1, "::error title=pin audit::adopter: bats check-pins --discover failed",
     "uses 'bats-lang/repository-prototype/.github/workflows/canonical-files-recheck.yml' is pinned by commit and is in no workflow-pins list of the relock caller (relock.yml): the daily relock never moves it",
     "1 repository errors", "relock.yml: not canonical") end

(* The nearest refused input: the new form of pwa's relock caller with one byte of the recheck's workflow-pins line changed (offset 896 of the template, inside `bats-lang`) is neither form *)
fn test_repinning_relock_canonical_files_recheck_line_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/repinning-relock-recheck-changed"
  val () = _plant_relock_adopter(dir, "templates/relock-repin.yml", "13", 896, false)
in _judge(dir, 1, "::error title=pin audit::adopter: .github/workflows/relock.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The relock caller of quire from its template, beside the recheck caller, passes the file audit and bats check-pins --discover:
   the template lists the recheck's pin in workflow-pins (repository-prototype#971, keyword: relock recheck pin) *)
fn test_quire_relock_with_recheck_caller_passes (): bool = let
  val dir = "build/pin-audit-tests/quire-relock-recheck-caller"
  val () = _plant_relock_adopter(dir, "templates/relock-quire.yml", "17", ~1, true)
in _judge(dir, 0, ".github/workflows/relock.yml: pass, equal to the template relock-quire.yml", ".github/workflows/canonical-files-recheck.yml: pass, equal to the template canonical-files-recheck.yml", "0 repository errors", "::error") end

(* The old form of quire's relock caller (repository-prototype#971: before the recheck's pin and its tools-ref copy) stays beside the new one for one cycle and passes by its own name *)
fn test_quire_relock_before_canonical_files_recheck_passes (): bool = let
  val dir = "build/pin-audit-tests/quire-relock-before-recheck"
  val () = _plant_relock_adopter(dir, "templates/relock-quire-before-canonical-files-recheck.yml", "17", ~1, false)
in _judge(dir, 0, ".github/workflows/relock.yml: pass, equal to the template relock-quire-before-canonical-files-recheck.yml", "0 not canonical", "0 repository errors", "::error") end

(* ... but beside the recheck caller that old form fails bats check-pins --discover with quire#1368's line: the relock never moves that pin *)
fn test_quire_relock_before_canonical_files_recheck_with_recheck_caller_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-relock-before-recheck-adopted"
  val () = _plant_relock_adopter(dir, "templates/relock-quire-before-canonical-files-recheck.yml", "17", ~1, true)
in _judge(dir, 1, "::error title=pin audit::adopter: bats check-pins --discover failed",
     "uses 'bats-lang/repository-prototype/.github/workflows/canonical-files-recheck.yml' is pinned by commit and is in no workflow-pins list of the relock caller (relock.yml): the daily relock never moves it",
     "1 repository errors", "relock.yml: not canonical") end

(* The nearest refused input: the new form of quire's relock caller with one byte of the recheck's workflow-pins line changed (offset 968 of the template, inside `bats-lang`) is neither form *)
fn test_quire_relock_canonical_files_recheck_line_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-relock-recheck-changed"
  val () = _plant_relock_adopter(dir, "templates/relock-quire.yml", "17", 968, false)
in _judge(dir, 1, "::error title=pin audit::adopter: .github/workflows/relock.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The relock caller of quire with its comments (quire's relock.yml on main) from its template, beside the recheck caller, passes the file audit and bats check-pins --discover:
   the template lists the recheck's pin in workflow-pins (repository-prototype#971, keyword: relock recheck pin) *)
fn test_quire_relock_artifact_upload_with_recheck_caller_passes (): bool = let
  val dir = "build/pin-audit-tests/quire-relock-artifact-upload-recheck-caller"
  val () = _plant_relock_adopter(dir, "templates/relock-quire-artifact-upload.yml", "17", ~1, true)
in _judge(dir, 0, ".github/workflows/relock.yml: pass, equal to the template relock-quire-artifact-upload.yml", ".github/workflows/canonical-files-recheck.yml: pass, equal to the template canonical-files-recheck.yml", "0 repository errors", "::error") end

(* The old form of quire's relock caller with its comments (quire's relock.yml on main) (repository-prototype#971: before the recheck's pin and its tools-ref copy) stays beside the new one for one cycle and passes by its own name *)
fn test_quire_relock_before_comments_before_canonical_files_recheck_passes (): bool = let
  val dir = "build/pin-audit-tests/quire-relock-before-comments-before-recheck"
  val () = _plant_relock_adopter(dir, "templates/relock-quire-before-comments-before-canonical-files-recheck.yml", "17", ~1, false)
in _judge(dir, 0, ".github/workflows/relock.yml: pass, equal to the template relock-quire-before-comments-before-canonical-files-recheck.yml", "0 not canonical", "0 repository errors", "::error") end

(* ... but beside the recheck caller that old form fails bats check-pins --discover with quire#1368's line: the relock never moves that pin *)
fn test_quire_relock_before_comments_before_canonical_files_recheck_with_recheck_caller_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-relock-before-comments-before-recheck-adopted"
  val () = _plant_relock_adopter(dir, "templates/relock-quire-before-comments-before-canonical-files-recheck.yml", "17", ~1, true)
in _judge(dir, 1, "::error title=pin audit::adopter: bats check-pins --discover failed",
     "uses 'bats-lang/repository-prototype/.github/workflows/canonical-files-recheck.yml' is pinned by commit and is in no workflow-pins list of the relock caller (relock.yml): the daily relock never moves it",
     "1 repository errors", "relock.yml: not canonical") end

(* The nearest refused input: the new form of quire's relock caller with its comments (quire's relock.yml on main) with one byte of the recheck's workflow-pins line changed (offset 1435 of the template, inside `bats-lang`) is neither form *)
fn test_quire_relock_artifact_upload_canonical_files_recheck_line_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-relock-artifact-upload-recheck-changed"
  val () = _plant_relock_adopter(dir, "templates/relock-quire-artifact-upload.yml", "17", 1435, false)
in _judge(dir, 1, "::error title=pin audit::adopter: .github/workflows/relock.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* quire's relock caller: the relock caller from its template, beside the recheck caller and the supersede caller, passes the file audit and bats check-pins --discover:
   the template lists supersede-check.yml and its tools-ref copy (repository-prototype#994, keyword: relock supersede pin) *)
fn test_quire_relock_with_supersede_caller_passes (): bool = let
  val dir = "build/pin-audit-tests/quire_relock-supersede-caller"
  val () = _plant_relock_adopter_with(dir, "templates/relock-quire.yml", "17", ~1, true, true)
in _judge(dir, 0, ".github/workflows/relock.yml: pass, equal to the template relock-quire.yml", ".github/workflows/supersede.yml: pass, equal to the template supersede.yml", "0 repository errors", "::error") end

(* The nearest refused input: the new form (quire's relock caller) with one byte of the supersede workflow-pins line changed (offset 1053 of the template, inside `bats-lang`) is not canonical *)
fn test_quire_relock_supersede_line_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire_relock-supersede-changed"
  val () = _plant_relock_adopter_with(dir, "templates/relock-quire.yml", "17", 1053, true, true)
in _judge(dir, 1, "::error title=pin audit::adopter: .github/workflows/relock.yml: not canonical", "1 not canonical", "", ".github/workflows/relock.yml: pass") end

(* quire's relock caller with its comments (quire's relock.yml on main): the relock caller from its template, beside the recheck caller and the supersede caller, passes the file audit and bats check-pins --discover:
   the template lists supersede-check.yml and its tools-ref copy (repository-prototype#994, keyword: relock supersede pin) *)
fn test_quire_relock_artifact_upload_with_supersede_caller_passes (): bool = let
  val dir = "build/pin-audit-tests/quire_relock_artifact_upload-supersede-caller"
  val () = _plant_relock_adopter_with(dir, "templates/relock-quire-artifact-upload.yml", "17", ~1, true, true)
in _judge(dir, 0, ".github/workflows/relock.yml: pass, equal to the template relock-quire-artifact-upload.yml", ".github/workflows/supersede.yml: pass, equal to the template supersede.yml", "0 repository errors", "::error") end

(* The nearest refused input: the new form (quire's relock caller with its comments (quire's relock.yml on main)) with one byte of the supersede workflow-pins line changed (offset 1520 of the template, inside `bats-lang`) is neither form *)
fn test_quire_relock_artifact_upload_supersede_line_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire_relock_artifact_upload-supersede-changed"
  val () = _plant_relock_adopter_with(dir, "templates/relock-quire-artifact-upload.yml", "17", 1520, true, true)
in _judge(dir, 1, "::error title=pin audit::adopter: .github/workflows/relock.yml: not canonical", "1 not canonical", "", ".github/workflows/relock.yml: pass") end

(* The new form of the compiler's relock caller (repository-prototype#599: the check-aggregate action in workflow-pins) and the old form kept beside it for one cycle both pass, each by its own template's name *)
fn test_regenerating_relock_check_aggregate_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/regenerate-aggregate-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "relock.yml", "templates/relock-regenerate.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "41", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "relock.yml", "templates/relock-regenerate-before-check-aggregate.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "41", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nold-form\n")
in _judge(dir, 0, ".github/workflows/relock.yml: pass, equal to the template relock-regenerate.yml", ".github/workflows/relock.yml: pass, equal to the template relock-regenerate-before-check-aggregate.yml", "0 not canonical", "::error") end

(* The nearest refused input: the new form with one byte of the check-aggregate line changed (offset 1455 of the template, inside `bats-lang`) is neither form *)
fn test_regenerating_relock_check_aggregate_line_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/regenerate-aggregate-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "relock.yml", "templates/relock-regenerate.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "41", 1455)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/relock.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The new form of the compiler's relock caller (repository-prototype#785: regenerate calls `bats _bootstrap`, bats#665) and the old form kept beside it for one cycle (scripts/bootstrap-c.sh) both pass, each by its own template's name *)
fn test_regenerating_relock_bootstrap_command_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/regenerate-bootstrap-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "relock.yml", "templates/relock-regenerate.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "41", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "relock.yml", "templates/relock-regenerate-before-bootstrap-command.yml", "89abcdef0123456789abcdef0123456789abcdef", "repository-prototype main 89abcde", "41", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nold-form\n")
in _judge(dir, 0, ".github/workflows/relock.yml: pass, equal to the template relock-regenerate.yml", ".github/workflows/relock.yml: pass, equal to the template relock-regenerate-before-bootstrap-command.yml", "0 not canonical", "::error") end

(* A canonical file with one byte changed fails *)
fn test_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/one-byte"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check.yml", "0123456789abcdef0123456789abcdef01234567", "repository-prototype main 0123456", "17", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The commit hole outside its class (uppercase digits) fails *)
fn test_commit_hole_outside_class_fails (): bool = let
  val dir = "build/pin-audit-tests/commit-hole"
  val () = _fresh(dir)
  val () = _plant(dir, "bad")
  val () = _fill(dir, "bad", "check.yml", "templates/check.yml", "0123456789ABCDEF0123456789abcdef01234567", "repository-prototype main 0123456", "17", ~1)
  val () = _commit(dir, "bad")
  val () = _names(dir, "bad\n")
in _judge(dir, 1, "bad: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The comment hole outside its class (a tab) fails *)
fn test_comment_hole_outside_class_fails (): bool = let
  val dir = "build/pin-audit-tests/comment-hole"
  val () = _fresh(dir)
  val () = _plant(dir, "bad")
  val () = _fill(dir, "bad", "check.yml", "templates/check.yml", "0123456789abcdef0123456789abcdef01234567", "a\tb", "17", ~1)
  val () = _commit(dir, "bad")
  val () = _names(dir, "bad\n")
in _judge(dir, 1, "bad: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The minute hole outside its class (three digits) fails *)
fn test_minute_hole_outside_class_fails (): bool = let
  val dir = "build/pin-audit-tests/minute-hole"
  val () = _fresh(dir)
  val () = _plant(dir, "bad")
  val () = _fill(dir, "bad", "relock.yml", "templates/relock.yml", "0123456789abcdef0123456789abcdef01234567", "repository-prototype main 0123456", "123", ~1)
  val () = _commit(dir, "bad")
  val () = _names(dir, "bad\n")
in _judge(dir, 1, "bad: .github/workflows/relock.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* A file listed with two hashes passes with the current one *)
fn test_listed_current_hash_passes (): bool = let
  val dir = "build/pin-audit-tests/hash-current"
  val () = _fresh(dir)
  val () = _plant(dir, "bespoke")
  val () = _workflow(dir, "bespoke", "own.yml", "name: own\non: push\n")
  val () = _commit(dir, "bespoke")
  val () = _names(dir, "bespoke\n")
  val () = _allow(dir, "bespoke/.github/workflows/own.yml", "name: own\non: push\n", "name: next\non: push\n", "bespoke#1")
in _judge(dir, 0, "own.yml: pass, its sha256 is the current hash of tools/pin-audit/allowlist.txt line 1", "1 passed by an allowlisted hash", "", "::error") end

(* ... and with the next one *)
fn test_listed_next_hash_passes (): bool = let
  val dir = "build/pin-audit-tests/hash-next"
  val () = _fresh(dir)
  val () = _plant(dir, "bespoke")
  val () = _workflow(dir, "bespoke", "own.yml", "name: next\non: push\n")
  val () = _commit(dir, "bespoke")
  val () = _names(dir, "bespoke\n")
  val () = _allow(dir, "bespoke/.github/workflows/own.yml", "name: own\non: push\n", "name: next\non: push\n", "bespoke#1")
in _judge(dir, 0, "own.yml: pass, its sha256 is the next hash of tools/pin-audit/allowlist.txt line 1", "1 passed by an allowlisted hash", "", "::error") end

(* ... and fails with a third *)
fn test_listed_third_hash_fails (): bool = let
  val dir = "build/pin-audit-tests/hash-third"
  val () = _fresh(dir)
  val () = _plant(dir, "bespoke")
  val () = _workflow(dir, "bespoke", "own.yml", "name: third\non: push\n")
  val () = _commit(dir, "bespoke")
  val () = _names(dir, "bespoke\n")
  val () = _allow(dir, "bespoke/.github/workflows/own.yml", "name: own\non: push\n", "name: next\non: push\n", "bespoke#1")
in _judge(dir, 1, "bespoke: .github/workflows/own.yml: not canonical: its sha256 ", "is not listed for it in tools/pin-audit/allowlist.txt", "1 not canonical", "pass, its") end

(* The comment `canonical` names no ticket: every entry names the p2 ticket
   that says to fix its file, so the entry fails the audit *)
fn test_canonical_comment_fails (): bool = let
  val dir = "build/pin-audit-tests/canonical-comment"
  val () = _fresh(dir)
  val () = _plant(dir, "bespoke")
  val () = _workflow(dir, "bespoke", "own.yml", "name: own\non: push\n")
  val () = _commit(dir, "bespoke")
  val () = _names(dir, "bespoke\n")
  val () = _allow(dir, "bespoke/.github/workflows/own.yml", "name: own\non: push\n", "", "canonical")
in _judge(dir, 1, "allowlist.txt line 1: it has no ticket comment", "bespoke: .github/workflows/own.yml: not canonical", "1 entries, 1 failing", "pass, its") end

(* An entry with no ticket comment fails the audit, named, and lists
   nothing *)
fn test_entry_without_ticket_comment_fails (): bool = let
  val dir = "build/pin-audit-tests/no-comment"
  val () = _fresh(dir)
  val () = _plant(dir, "bespoke")
  val () = _workflow(dir, "bespoke", "own.yml", "name: own\non: push\n")
  val () = _commit(dir, "bespoke")
  val () = _names(dir, "bespoke\n")
  val () = _allow(dir, "bespoke/.github/workflows/own.yml", "name: own\non: push\n", "", "")
in _judge(dir, 1, "::error title=pin audit::allowlist.txt line 1: it has no ticket comment", "bespoke: .github/workflows/own.yml: not canonical", "1 entries, 1 failing", "pass, its") end

(* A comment that names no ticket fails the same way *)
fn test_entry_with_other_comment_fails (): bool = let
  val dir = "build/pin-audit-tests/other-comment"
  val () = _fresh(dir)
  val () = _plant(dir, "bespoke")
  val () = _workflow(dir, "bespoke", "own.yml", "name: own\non: push\n")
  val () = _commit(dir, "bespoke")
  val () = _names(dir, "bespoke\n")
  val () = _allow(dir, "bespoke/.github/workflows/own.yml", "name: own\non: push\n", "", "fix it later")
in _judge(dir, 1, "allowlist.txt line 1: it has no ticket comment", "bespoke: .github/workflows/own.yml: not canonical", "", "pass, its") end

(* Three hashes are not an entry, and a file listed twice is not either *)
fn test_malformed_entries_fail (): bool = let
  val dir = "build/pin-audit-tests/malformed"
  val () = _fresh(dir)
  val () = _plant(dir, "bespoke")
  val () = _workflow(dir, "bespoke", "own.yml", "name: own\non: push\n")
  val () = _commit(dir, "bespoke")
  val () = _names(dir, "bespoke\n")
  val () = _allow_raw(dir, "bespoke/a.yml 0000000000000000000000000000000000000000000000000000000000000000 1111111111111111111111111111111111111111111111111111111111111111 2222222222222222222222222222222222222222222222222222222222222222 # bespoke#1\nbespoke/b.yml 0000000000000000000000000000000000000000000000000000000000000000 # bespoke#1\nbespoke/b.yml 1111111111111111111111111111111111111111111111111111111111111111 # bespoke#1\nbespoke/c.yml 00 # bespoke#1\nnot an entry\n")
in _judge(dir, 1, "allowlist.txt line 1: it is not one or two hashes", "allowlist.txt line 3: it is listed twice", "allowlist.txt line 4: it has no 64-digit lowercase sha256", "") end

(* A repository with no CI input at all fails, named: bats check-pins --discover exits 2 for it, and a
   nonzero exit is a failure of the repository *)
fn test_repository_without_workflows_fails (): bool = let
  val dir = "build/pin-audit-tests/no-workflows"
  val () = _fresh(dir)
  val () = _plant(dir, "quiet")
  val () = _put(dir, "quiet", "", "README.md", "nothing here\n")
  val () = _commit(dir, "quiet")
  val () = _names(dir, "quiet\n")
in _judge(dir, 1, "::error title=pin audit::quiet: bats check-pins --discover failed: a CI input", "1 repositories, 0 workflow files", "1 repository errors", "pass, ") end

(* A path over the bound is a failure of its own, said and counted *)
fn test_path_over_bound_fails (): bool = let
  val dir = "build/pin-audit-tests/long-path"
  val () = _fresh(dir)
  val () = _plant(dir, "long")
  val () = _workflow(dir, "long", "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa.yml", "name: x\n")
  val () = _commit(dir, "long")
  val () = _names(dir, "long\n")
in _judge(dir, 1, "over the bound: its path is 258 bytes, longer than the 255", "1 over the bound", "", "pass, ") end

(* A file over the bound is a failure of its own, said and counted *)
fn test_file_over_bound_fails (): bool = let
  val dir = "build/pin-audit-tests/big-file"
  val () = _fresh(dir)
  val () = _plant(dir, "big")
  var text : $B.sized_rope = $B.sized_rope_create()
  val () = _put_repeated(text, 600000)
  val () = _put_rope(dir, "big", ".github/workflows/", "big.yml", text)
  val () = _commit(dir, "big")
  val () = _names(dir, "big\n")
in _judge(dir, 1, "big: .github/workflows/big.yml: over the bound: the file is longer than the 524288 bytes", "1 over the bound", "", "pass, ") end

(* A file that is listed and also equals a template fails: exactly one holds *)
fn test_listed_and_template_fails (): bool = let
  val dir = "build/pin-audit-tests/both"
  val () = _fresh(dir)
  val () = _plant(dir, "both")
  val () = _fill(dir, "both", "publish.yml", "templates/publish.yml", "0123456789abcdef0123456789abcdef01234567", "repository-prototype main 0123456", "0", ~1)
  val () = _commit(dir, "both")
  val () = _names(dir, "both\n")
  val () = _allow(dir, "both/.github/workflows/publish.yml", "# Publishes this package to bats-lang/repository-prototype when src/ or\n# bats.toml changes on main. See PUBLISHING-SETUP.md there. Called by\n# commit, which the daily relock moves (bats-lang/repository-prototype#269).\n# The schedule publishes again what a failed run did not; it ends \"already\n# published\" when main's source is (bats-lang/repository-prototype#1105).\nname: publish\non:\n  push:\n    branches: [main]\n    paths: ['src/**', 'bats.toml']\n  schedule:\n    - cron: '41 6 * * *'\n  workflow_dispatch:\njobs:\n  publish:\n    uses: bats-lang/repository-prototype/.github/workflows/publish.yml@0123456789abcdef0123456789abcdef01234567 # repository-prototype main 0123456\n    secrets: inherit\n", "", "both#1")
in _judge(dir, 1, "both: .github/workflows/publish.yml: not canonical: its sha256 is listed in tools/pin-audit/allowlist.txt line 1 and it equals the template publish.yml", "drop the allowlist entry", "", "pass, ") end

(* A symbolic link named like a workflow fails *)
fn test_symbolic_link_fails (): bool = let
  val dir = "build/pin-audit-tests/symlink"
  val () = _fresh(dir)
  val () = _plant(dir, "link")
  val () = _workflow(dir, "link", "real.yml", "name: real\n")
  val _ = run_ok("ln", args3(arg_text("-s"), arg_text("real.yml"), join_text2(dir, "/planted/link.git/.github/workflows/link.yml")))
  val () = _commit(dir, "link")
  val () = _names(dir, "link\n")
in _judge(dir, 1, "link: .github/workflows/link.yml: not canonical: it is a symbolic link", "link.yml", "", "") end

(* A repository that cannot be cloned is an error of its own *)
fn test_missing_repository_fails (): bool = let
  val dir = "build/pin-audit-tests/missing"
  val () = _fresh(dir)
  val () = _names(dir, "missing\n")
in _judge(dir, 1, "::error title=pin audit::missing: cannot be cloned", "1 repository errors", "== failing repositories: missing", "") end

(* A name that is not a path-safe name is never put in a path *)
fn test_unsafe_name_fails (): bool = let
  val dir = "build/pin-audit-tests/unsafe-name"
  val () = _fresh(dir)
  val () = _names(dir, "../x\n")
in _judge(dir, 1, "::error title=pin audit::../x: the repository's name is not one the audit will put in a path", "1 repository errors", "", "cannot be cloned") end

(* A failing gh, a list longer than the buffer and an empty list fail the run *)
fn test_gh_failure_fails (): bool = let
  val dir = "build/pin-audit-tests/gh-fails"
  val () = _fresh(dir)
  val () = _flag(dir, "gh-fail")
in _judge(dir, 1, "::error title=pin audit::the organisation's repositories could not be listed", "failed: exited with status 1", "", "== 0") end

(* A repository with no commit is cloned and its workflow files cannot be listed (git ls-tree HEAD exits
   128): the repository's error line, process's message for the exit, and the line of its own *)
fn test_ls_tree_failure_is_reported (): bool = let
  val dir = "build/pin-audit-tests/no-commit"
  val () = _fresh(dir)
  val () = _plant(dir, "nocommit")
  val () = _names(dir, "nocommit\n")
in _judge(dir, 1, "::error title=pin audit::nocommit: git ls-tree could not list .github/workflows", "failed: exited with status 128", "2 repository errors", "") end

fn test_gh_list_over_bound_fails (): bool = let
  val dir = "build/pin-audit-tests/gh-flood"
  val () = _fresh(dir)
  val () = _flag(dir, "gh-flood")
in _judge(dir, 1, "the list of the organisation's repositories is longer than the 524288 bytes", "", "", "== 0") end

fn test_empty_list_fails (): bool = let
  val dir = "build/pin-audit-tests/empty-list"
  val () = _fresh(dir)
in _judge(dir, 1, "the list held no repository", "", "", "") end

(* ============================================================
   --repository (bats-lang/repository-prototype#405)
   ============================================================ *)

(* The options `--repository <name>` *)
fn _only {name_len:nat | name_len < 100} (name: string name_len): $L.listv($P.arg_entry) =
  args2(arg_text("--repository"), arg_text(name))

(* A repository whose one file is a canonical check.yml *)
fn _plant_fine {dir_len,name_len:nat | dir_len < 200; name_len < 100} (dir: string dir_len, name: string name_len): void = let
  val () = _plant(dir, name)
  val () = _fill(dir, name, "check.yml", "templates/check.yml", "0123456789abcdef0123456789abcdef01234567", "repository-prototype main 0123456", "17", ~1)
in _commit(dir, name) end

(* A repository whose one file is a check.yml that is not canonical *)
fn _plant_diverging {dir_len,name_len:nat | dir_len < 200; name_len < 100} (dir: string dir_len, name: string name_len): void = let
  val () = _plant(dir, name)
  val () = _workflow(dir, name, "check.yml", "name: my own check\non: push\n")
in _commit(dir, name) end

(* --repository audits that repository alone, passing: the stand-in gh fails if it is asked for a list, and the list names another *)
fn test_repository_option_passes (): bool = let
  val dir = "build/pin-audit-tests/only-passes"
  val () = _fresh(dir)
  val () = _plant_fine(dir, "fine")
  val () = _plant_diverging(dir, "other")
  val () = _names(dir, "other\nfine\n")
  val () = _flag(dir, "gh-fail")
in _judge_run(dir, _only("fine"), "GH_TOKEN=", 0, "== fine\n", "1 repositories, 1 workflow files", ".github/workflows/check.yml: pass, equal to the template check.yml", "other") end

(* ... failing, with the repository named and no other *)
fn test_repository_option_fails (): bool = let
  val dir = "build/pin-audit-tests/only-fails"
  val () = _fresh(dir)
  val () = _plant_fine(dir, "fine")
  val () = _plant_diverging(dir, "bad")
  val () = _names(dir, "fine\nbad\n")
  val () = _flag(dir, "gh-fail")
in _judge_run(dir, _only("bad"), "GH_TOKEN=", 1, "::error title=pin audit::bad: .github/workflows/check.yml: not canonical", "1 repositories, 1 workflow files", "== failing repositories: bad", "fine") end

(* Without the option every repository of the stand-in gh's list is audited *)
fn test_without_option_audits_every_repository (): bool = let
  val dir = "build/pin-audit-tests/every"
  val () = _fresh(dir)
  val () = _plant_fine(dir, "fine")
  val () = _plant_diverging(dir, "bad")
  val () = _names(dir, "fine\nbad\n")
in _judge(dir, 1, "== fine\n", "== bad\n", "== 2 repositories, 2 workflow files: 0 passed by an allowlisted hash, 1 passed by a template, 1 not canonical, 0 over the bound, 0 unreadable; 0 repository errors", "") end

(* Arguments that are not the options are refused with status 2, and nothing is audited *)
fn test_unknown_option_refused (): bool = let
  val dir = "build/pin-audit-tests/option-unknown"
  val () = _fresh(dir)
in _judge_run(dir, args1(arg_text("--bogus")), "GH_TOKEN=", 2, "usage: pin_audit [--repository <name>] [--file-tickets]", "", "", "== ") end

fn test_repository_without_name_refused (): bool = let
  val dir = "build/pin-audit-tests/option-no-name"
  val () = _fresh(dir)
in _judge_run(dir, args1(arg_text("--repository")), "GH_TOKEN=", 2, "usage: pin_audit", "", "", "== ") end

fn test_repository_twice_refused (): bool = let
  val dir = "build/pin-audit-tests/option-twice"
  val () = _fresh(dir)
in _judge_run(dir, args4(arg_text("--repository"), arg_text("a"), arg_text("--repository"), arg_text("b")), "GH_TOKEN=", 2, "usage: pin_audit", "", "", "== ") end

(* ============================================================
   bats check-pins --discover (bats-lang/repository-prototype#405)
   ============================================================ *)

(* A repository that passes says that the checker ran in its clone *)
fn test_checker_runs_in_the_clone (): bool = let
  val dir = "build/pin-audit-tests/checker-runs"
  val () = _fresh(dir)
  val () = _plant_fine(dir, "fine")
in _judge_run(dir, _only("fine"), "GH_TOKEN=", 0, "== fine\n   bats check-pins --discover:\n", "0 repository errors", "", "failed") end

(* A clone with a floating input fails with the repository named and the checker's own failure under it, though
   the file is listed (so the file audit passes and the checker is the only failure) *)
fn test_floating_input_fails (): bool = let
  val dir = "build/pin-audit-tests/floating"
  val () = _fresh(dir)
  val () = _plant(dir, "floating")
  val () = _workflow(dir, "floating", "own.yml", "name: own\non: push\njobs:\n  build:\n    runs-on: ubuntu-latest\n")
  val () = _commit(dir, "floating")
  val () = _allow(dir, "floating/.github/workflows/own.yml", "name: own\non: push\njobs:\n  build:\n    runs-on: ubuntu-latest\n", "", "floating#1")
in _judge_run(dir, _only("floating"), "GH_TOKEN=", 1, "::error title=pin audit::floating: bats check-pins --discover failed: a CI input",
     ".github/workflows/own.yml:5:", "1 repository errors", "not canonical:") end

(* ============================================================
   The ticket of a diverging repository (bats-lang/repository-prototype#405)
   ============================================================ *)

(* The options `--repository <name> --file-tickets` *)
fn _only_with_tickets {name_len:nat | name_len < 100} (name: string name_len): $L.listv($P.arg_entry) =
  args3(arg_text("--repository"), arg_text(name), arg_text("--file-tickets"))

(* A repository with two offending files: a check.yml and a relock.yml (cron minute 41) that are neither listed nor templates *)
fn _plant_two_offenders {dir_len,name_len:nat | dir_len < 200; name_len < 100} (dir: string dir_len, name: string name_len): void = let
  val () = _plant(dir, name)
  val () = _workflow(dir, name, "check.yml", "name: my own check\non: push\n")
  val () = _workflow(dir, name, "relock.yml", "name: relock\non:\n  schedule:\n    - cron: '41 5 * * *'\n")
in _commit(dir, name) end

(* The body of the ticket for _plant_two_offenders: the check.yml and the relock.yml of the templates with the checkout's commit
   (the case's directory has one fixed commit), its comment and the repository's own minute 41 *)
fn _expect_two_offenders {name_len:nat | name_len < 100} (name: string name_len): $B.sized_rope = let
  var body : $B.sized_rope = $B.sized_rope_create()
  val () = _expect_start(body)
  val () = _expect_section(body, ".github/workflows/check.yml", "templates/check.yml", "8a556d1e80eed22883318e2c6d9a1c7c299ca140", "repository-prototype main 8a556d1", "41")
  val () = _expect_section(body, ".github/workflows/relock.yml", "templates/relock.yml", "8a556d1e80eed22883318e2c6d9a1c7c299ca140", "repository-prototype main 8a556d1", "41")
  val () = _expect_end(body, name)
in body end

(* Two offending files: one created ticket, titled by the repository, labelled p0, whose body has each file's path and its
   whole correct text; the open tickets were listed first, and nothing was edited *)
fn test_two_offenders_get_one_created_ticket (): bool = let
  val dir = "build/pin-audit-tests/ticket-created"
  val () = _fresh(dir)
  val () = _plant_two_offenders(dir, "diverge")
  val judged = _judge_run(dir, _only_with_tickets("diverge"), "GH_TOKEN=test-token", 1,
    "   ticket created: https://example.invalid/create\n", "== 1 repositories, 2 workflow files: 0 passed by an allowlisted hash, 0 passed by a template, 2 not canonical", "== failing repositories: diverge", "ticket updated")
  val listed = _file_judge(dir, "gh-calls.txt", "gh issue list -R bats-lang/diverge --state open --limit 100 --search Make diverge's workflow and issue-template files canonical in:title --json number,title --jq", "issue edit")
  val created = _file_judge(dir, "gh-calls.txt", "gh issue create -R bats-lang/diverge --title Make diverge's workflow and issue-template files canonical --label p0 --body-file audit-clones/diverge.ticket.md\n", "issue edit")
  val body = _body_is(dir, "diverge", _expect_two_offenders("diverge"))
in judged && listed && created && body end

(* A ticket of the title that is open gets its body replaced: one edit, no create, the same body *)
fn test_open_ticket_is_edited (): bool = let
  val dir = "build/pin-audit-tests/ticket-edited"
  val () = _fresh(dir)
  val () = _plant_two_offenders(dir, "diverge")
  val () = _put(dir, "diverge", "", "unrelated.txt", "x\n")
  val _ = write_rope(join_path3(dir, "/", "gh-open.txt"), let var open : $B.sized_rope = $B.sized_rope_create() val () = $B.sized_rope_bput(open, "7\n") in open end)
  val judged = _judge_run(dir, _only_with_tickets("diverge"), "GH_TOKEN=test-token", 1,
    "   ticket updated: https://example.invalid/edit\n", "2 not canonical", "== failing repositories: diverge", "ticket created")
  val edited = _file_judge(dir, "gh-calls.txt", "gh issue edit 7 -R bats-lang/diverge --body-file audit-clones/diverge.ticket.md\n", "issue create")
  val body = _body_is(dir, "diverge", _expect_two_offenders("diverge"))
in judged && edited && body end

(* A repository that passes gets no ticket: gh is not called for one *)
fn test_passing_repository_gets_no_ticket (): bool = let
  val dir = "build/pin-audit-tests/ticket-none"
  val () = _fresh(dir)
  val () = _plant_fine(dir, "fine")
  val judged = _judge_run(dir, _only_with_tickets("fine"), "GH_TOKEN=test-token", 0, "== fine\n", "1 passed by a template", "", "ticket created")
  val none = _file_judge(dir, "gh-calls.txt", "", "issue")
in judged && none end

(* A missing token (GH_TOKEN empty, as the workflow's secret is when it is not set) exits 1 with a message naming AUDIT_TOKEN,
   audits nothing and calls gh for nothing *)
fn test_missing_token_files_nothing (): bool = let
  val dir = "build/pin-audit-tests/ticket-no-token"
  val () = _fresh(dir)
  val () = _plant_two_offenders(dir, "diverge")
  val judged = _judge_run(dir, _only_with_tickets("diverge"), "GH_TOKEN=", 1,
    "::error title=pin audit::AUDIT_TOKEN is missing", "nothing was filed", "", "== ")
  val none = _file_judge(dir, "gh-calls.txt", "", "issue")
in judged && none end

(* The minute is 17 when the offending relock.yml has no cron line, and a file with no template of its name says so, with its hash *)
fn test_minute_seventeen_and_file_without_template (): bool = let
  val dir = "build/pin-audit-tests/ticket-seventeen"
  val () = _fresh(dir)
  val () = _plant(dir, "odd")
  val () = _workflow(dir, "odd", "relock.yml", "name: relock\non: push\n")
  val () = _workflow(dir, "odd", "deploy.yml", "name: deploy\non: push\n")
  val () = _commit(dir, "odd")
  val judged = _judge_run(dir, _only_with_tickets("odd"), "GH_TOKEN=test-token", 1, "ticket created", "2 not canonical", "", "ticket updated")
  var expected : $B.sized_rope = $B.sized_rope_create()
  val () = _expect_start(expected)
  val () = $B.sized_rope_bput(expected, "## `.github/workflows/deploy.yml`\n\nNo template of this name is in tools/pin-audit/templates of bats-lang/repository-prototype, so the file has no correct text to show. Delete it, or list its sha256 ")
  val () = _hash_into(expected, "name: deploy\non: push\n")
  val () = $B.sized_rope_bput(expected, " in tools/pin-audit/allowlist.txt there with a ticket comment.\n\n")
  val () = _expect_section(expected, ".github/workflows/relock.yml", "templates/relock.yml", "8a556d1e80eed22883318e2c6d9a1c7c299ca140", "repository-prototype main 8a556d1", "17")
  val () = _expect_end(expected, "odd")
  val body = _body_is(dir, "odd", expected)
in judged && body end

(* A symbolic link has no sha256 to list: its section says to delete it *)
fn test_symbolic_link_section_says_delete (): bool = let
  val dir = "build/pin-audit-tests/ticket-symlink"
  val () = _fresh(dir)
  val () = _plant(dir, "link")
  val () = _workflow(dir, "link", "real.yml", "name: real\n")
  val _ = run_ok("ln", args3(arg_text("-s"), arg_text("real.yml"), join_text2(dir, "/planted/link.git/.github/workflows/link.yml")))
  val () = _commit(dir, "link")
  val () = _allow(dir, "link/.github/workflows/real.yml", "name: real\n", "", "link#1")
  val judged = _judge_run(dir, _only_with_tickets("link"), "GH_TOKEN=test-token", 1, "ticket created", "1 not canonical", "", "ticket updated")
  var expected : $B.sized_rope = $B.sized_rope_create()
  val () = _expect_start(expected)
  val () = $B.sized_rope_bput(expected, "## `.github/workflows/link.yml`\n\nNo template of this name is in tools/pin-audit/templates of bats-lang/repository-prototype, so the file has no correct text to show. Delete it.\n\n")
  val () = _expect_end(expected, "link")
  val body = _body_is(dir, "link", expected)
in judged && body end

(* ============================================================
   The required files (bats-lang/repository-prototype#487)
   ============================================================ *)

(* A repository that lacks a file tools/pin-audit/required.txt lists fails (as one file not canonical), and its ticket shows the
   template of that name filled; a comment line of the list is not an entry *)
fn test_missing_required_file_fails_and_is_ticketed (): bool = let
  val dir = "build/pin-audit-tests/required-missing"
  val () = _fresh(dir)
  val () = _plant_fine(dir, "norequired")
  val () = _required_raw(dir, "# the files every repository has\n.github/workflows/text-lint.yml\n")
  val judged = _judge_run(dir, _only_with_tickets("norequired"), "GH_TOKEN=test-token", 1,
    "::error title=pin audit::norequired: .github/workflows/text-lint.yml: missing: tools/pin-audit/required.txt lists it as a file every repository has",
    "== 1 repositories, 2 workflow files: 0 passed by an allowlisted hash, 1 passed by a template, 1 not canonical",
    "   ticket created: https://example.invalid/create\n", "ticket updated")
  var expected : $B.sized_rope = $B.sized_rope_create()
  val () = _expect_start(expected)
  val () = _expect_section(expected, ".github/workflows/text-lint.yml", "templates/text-lint.yml", "8a556d1e80eed22883318e2c6d9a1c7c299ca140", "repository-prototype main 8a556d1", "17")
  val () = _expect_end(expected, "norequired")
  val body = _body_is(dir, "norequired", expected)
in judged && body end

(* A repository that has the required file as the template passes *)
fn test_required_file_as_the_template_passes (): bool = let
  val dir = "build/pin-audit-tests/required-present"
  val () = _fresh(dir)
  val () = _plant(dir, "withlint")
  val () = _fill(dir, "withlint", "text-lint.yml", "templates/text-lint.yml", "0123456789abcdef0123456789abcdef01234567", "repository-prototype main 0123456", "17", ~1)
  val () = _commit(dir, "withlint")
  val () = _required_raw(dir, ".github/workflows/text-lint.yml\n")
in _judge_run(dir, _only("withlint"), "GH_TOKEN=", 0, "== withlint\n", "1 repositories, 1 workflow files", ".github/workflows/text-lint.yml: pass, equal to the template text-lint.yml", "missing") end

(* A required file that is there but is not the template fails as any file not canonical, and is not also missing *)
fn test_required_file_not_canonical_fails (): bool = let
  val dir = "build/pin-audit-tests/required-diverging"
  val () = _fresh(dir)
  val () = _plant(dir, "ownlint")
  val () = _workflow(dir, "ownlint", "text-lint.yml", "name: my own lint\non: push\n")
  val () = _commit(dir, "ownlint")
  val () = _required_raw(dir, ".github/workflows/text-lint.yml\n")
in _judge_run(dir, _only("ownlint"), "GH_TOKEN=", 1, "::error title=pin audit::ownlint: .github/workflows/text-lint.yml: not canonical", "1 repositories, 1 workflow files", "1 not canonical", "missing") end

(* text-lint.yml runs on pull_request, not pull_request_target, which GitHub blocks in public repositories since 2026-12-02
   (bats-lang/repository-prototype#879, keyword: text-lint pull-request): a caller on pull_request, written out, passes by the template text-lint.yml *)
fn test_text_lint_on_pull_request_passes (): bool = let
  val dir = "build/pin-audit-tests/text-lint-pull-request"
  val () = _fresh(dir)
  val () = _plant(dir, "withlint")
  val () = _workflow(dir, "withlint", "text-lint.yml", "# The form of every pull request body, one lint for every repository of the organisation\n# (bats-lang/repository-prototype#487): the first line is Fixes #N, one ticket, a Head line\n# that is the head, one generated-by footer. The result is the commit status text-lint on the\n# head, set again on every edit of the body. The work is the shared text-lint-check.yml,\n# called by commit; tools-ref is the same commit (a reusable workflow cannot read its own).\nname: text-lint\n\non:\n  pull_request:\n    types: [opened, edited, synchronize, reopened]\n\npermissions:\n  contents: read\n  statuses: write\n\njobs:\n  text-lint:\n    uses: bats-lang/repository-prototype/.github/workflows/text-lint-check.yml@0123456789abcdef0123456789abcdef01234567 # repository-prototype main 0123456\n    with:\n      tools-ref: 0123456789abcdef0123456789abcdef01234567\n")
  val () = _commit(dir, "withlint")
  val () = _required_raw(dir, ".github/workflows/text-lint.yml\n")
in _judge_run(dir, _only("withlint"), "GH_TOKEN=", 0, "== withlint\n", "1 repositories, 1 workflow files", ".github/workflows/text-lint.yml: pass, equal to the template text-lint.yml", "::error") end

(* ... and the form on pull_request_target, the one every repository has until its relock moves it, passes for one cycle by the old form, its own template (the overlap rule) *)
fn test_text_lint_on_pull_request_target_passes_as_the_old_form (): bool = let
  val dir = "build/pin-audit-tests/text-lint-old-form"
  val () = _fresh(dir)
  val () = _plant(dir, "withlint")
  val () = _fill(dir, "withlint", "text-lint.yml", "templates/text-lint-before-pull-request.yml", "0123456789abcdef0123456789abcdef01234567", "repository-prototype main 0123456", "17", ~1)
  val () = _commit(dir, "withlint")
  val () = _required_raw(dir, ".github/workflows/text-lint.yml\n")
in _judge_run(dir, _only("withlint"), "GH_TOKEN=", 0, "== withlint\n", "1 repositories, 1 workflow files", ".github/workflows/text-lint.yml: pass, equal to the template text-lint-before-pull-request.yml", "::error") end


(* review-gate.yml no longer runs on pull_request_target, which GitHub blocks in public repositories since 2026-12-02, and
   review-gate-relay.yml sets adversarial-review pending on a push (bats-lang/repository-prototype#910, keyword: review-gate
   pull-request): bridge's two files as they stand pass for one cycle by the old forms, their own templates (the overlap rule) *)
fn test_review_gate_old_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/review-gate-old-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "gated")
  val () = _fill(dir, "gated", "review-gate.yml", "templates/review-gate-before-pull-request.yml", "x", "x", "7", ~1)
  val () = _fill(dir, "gated", "review-gate-relay.yml", "templates/review-gate-relay-before-pull-request.yml", "x", "x", "7", ~1)
  val () = _commit(dir, "gated")
in _judge_run(dir, _only("gated"), "GH_TOKEN=", 0,
     ".github/workflows/review-gate.yml: pass, equal to the template review-gate-before-pull-request.yml", "1 repositories, 2 workflow files",
     ".github/workflows/review-gate-relay.yml: pass, equal to the template review-gate-relay-before-pull-request.yml", "::error") end


(* ============================================================
   The skip list (bats-lang/repository-prototype#430)
   ============================================================ *)

(* A repository named in tools/pin-audit/skipped.txt is not cloned and gets no ticket, though its file is not canonical; an
   unlisted one with a non-canonical file still fails and gets its ticket; the summary line names the skipped one *)
fn test_skipped_repository_is_neither_cloned_nor_ticketed (): bool = let
  val dir = "build/pin-audit-tests/skip-listed"
  val () = _fresh(dir)
  val () = _plant_diverging(dir, "relock-scratch")
  val () = _plant_diverging(dir, "bad")
  val () = _names(dir, "relock-scratch\nbad\n")
  val () = _skip_raw(dir, "# test\nrelock-scratch a fixture that is non-canonical on purpose\n")
  val judged = _judge_run(dir, args1(arg_text("--file-tickets")), "GH_TOKEN=test-token", 1,
    "== relock-scratch: skipped, listed in tools/pin-audit/skipped.txt (not cloned, no ticket)\n",
    "bad: .github/workflows/check.yml: not canonical",
    "1 not canonical, 0 over the bound, 0 unreadable; 0 repository errors; skipped (tools/pin-audit/skipped.txt): 1 relock-scratch\n== allowlist:",
    "relock-scratch: .github")
  val ticketed = _file_judge(dir, "gh-calls.txt", "issue create -R bats-lang/bad ", "relock-scratch")
  val not_cloned = (~constant_exists("build/pin-audit-tests/skip-listed/audit-clones/relock-scratch/.git/HEAD")): bool
  val cloned_other = constant_exists("build/pin-audit-tests/skip-listed/audit-clones/bad/.git/HEAD")
in judged && ticketed && not_cloned && cloned_other end

(* A skipped repository named by --repository is skipped too, and the run passes *)
fn test_skipped_repository_named_alone_passes (): bool = let
  val dir = "build/pin-audit-tests/skip-alone"
  val () = _fresh(dir)
  val () = _plant_diverging(dir, "relock-scratch")
  val () = _skip_raw(dir, "relock-scratch a fixture that is non-canonical on purpose\n")
  val judged = _judge_run(dir, _only("relock-scratch"), "GH_TOKEN=", 0, "== relock-scratch: skipped", "skipped (tools/pin-audit/skipped.txt): 1 relock-scratch", "skip list: 1 entries, 0 failing", ": not canonical")
  val not_cloned = (~constant_exists("build/pin-audit-tests/skip-alone/audit-clones/relock-scratch/.git/HEAD")): bool
in judged && not_cloned end

(* Names are exact: an entry for a prefix skips nothing else, and a run that skips nothing says so *)
fn test_skip_list_names_are_exact (): bool = let
  val dir = "build/pin-audit-tests/skip-exact"
  val () = _fresh(dir)
  val () = _plant_diverging(dir, "relock-scratch")
  val () = _names(dir, "relock-scratch\n")
  val () = _skip_raw(dir, "relock a prefix is not the name\nrelock-scratch-2 nor is a longer name\n")
in _judge(dir, 1, "relock-scratch: .github/workflows/check.yml: not canonical", "repository errors; skipped (tools/pin-audit/skipped.txt): 0\n", "2 entries, 0 failing", "skipped, listed") end

(* A line of the skip list with no reason, or that is not an entry, fails the audit and skips nothing *)
fn test_malformed_skip_list_fails (): bool = let
  val dir = "build/pin-audit-tests/skip-malformed"
  val () = _fresh(dir)
  val () = _plant_diverging(dir, "relock-scratch")
  val () = _names(dir, "relock-scratch\n")
  val () = _skip_raw(dir, "relock-scratch\n/bad name\n")
in _judge(dir, 1, "skipped.txt line 1: it has no reason after the name", "skipped.txt line 2: it does not start with a repository name", "skip list: 2 entries, 2 failing", "skipped, listed") end

(* ============================================================
   .github/ISSUE_TEMPLATE (bats-lang/repository-prototype#406)
   ============================================================ *)

(* The canonical ticket template, as bytes, one of whose bytes may be changed to `~` (mutate: its place, or ~1), as
   a file of the folder .github/ISSUE_TEMPLATE/ of the planted repository *)
fn _issue_template {dir_len,name_len,file_len:nat | dir_len < 200; name_len < 100; file_len < 300}
  (dir: string dir_len, name: string name_len, file: string file_len, mutate: int): void = let
  var template : $B.builder(0) = $B.create()
  val @(ended, _) = read_constant("templates/ISSUE_TEMPLATE/ticket.md", template)
  val @(template_array, template_len) = $B.to_arr(template)
  val @(template_frozen, template_view) = $A.freeze<byte>(template_array)
  var text : $B.sized_rope = $B.sized_rope_create()
  val () = _fill_loop(template_view, template_len, 0, text, "", "", "", mutate, 0)
  val () = $A.drop<byte>(template_frozen, template_view)
  val () = $A.free<byte>($A.thaw<byte>(template_frozen))
in _put_rope(dir, name, ".github/ISSUE_TEMPLATE/", file, text) end

(* A repository with a canonical check.yml and the issue-template file ticket.md, equal to the canonical one except for the byte at mutate *)
fn _plant_with_issue_template {dir_len,name_len:nat | dir_len < 200; name_len < 100} (dir: string dir_len, name: string name_len, mutate: int): void = let
  val () = _plant(dir, name)
  val () = _fill(dir, name, "check.yml", "templates/check.yml", "0123456789abcdef0123456789abcdef01234567", "repository-prototype main 0123456", "17", ~1)
  val () = _issue_template(dir, name, "ticket.md", mutate)
in _commit(dir, name) end

(* An issue-template file equal to the canonical one passes *)
fn test_issue_template_equal_passes (): bool = let
  val dir = "build/pin-audit-tests/issue-equal"
  val () = _fresh(dir)
  val () = _plant_with_issue_template(dir, "tidy", ~1)
  val () = _names(dir, "tidy\n")
in _judge(dir, 0, ".github/ISSUE_TEMPLATE/ticket.md: pass, equal to the template ticket.md with its holes filled", "1 repositories, 2 workflow files: 0 passed by an allowlisted hash, 2 passed by a template, 0 not canonical", " read, 0 failing", "::error") end

(* ... and the same file with one byte changed fails, named *)
fn test_issue_template_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/issue-changed"
  val () = _fresh(dir)
  val () = _plant_with_issue_template(dir, "drift", 100)
  val () = _names(dir, "drift\n")
in _judge(dir, 1, "::error title=pin audit::drift: .github/ISSUE_TEMPLATE/ticket.md: not canonical: its sha256 ", "is not listed for it in tools/pin-audit/allowlist.txt and it equals no template with its holes filled", "== failing repositories: drift", "ISSUE_TEMPLATE/ticket.md: pass") end

(* A file that is not the canonical one's name is judged by its bytes too: another name with the canonical bytes passes, another text fails *)
fn test_issue_template_other_text_fails (): bool = let
  val dir = "build/pin-audit-tests/issue-other"
  val () = _fresh(dir)
  val () = _plant(dir, "own")
  val () = _fill(dir, "own", "check.yml", "templates/check.yml", "0123456789abcdef0123456789abcdef01234567", "repository-prototype main 0123456", "17", ~1)
  val () = _put(dir, "own", ".github/ISSUE_TEMPLATE/", "bug.md", "---\nname: Bug\n---\n")
  val () = _commit(dir, "own")
  val () = _names(dir, "own\n")
in _judge(dir, 1, "own: .github/ISSUE_TEMPLATE/bug.md: not canonical", "1 not canonical", "", "bug.md: pass") end

(* A file listed by hash with a ticket comment passes *)
fn test_issue_template_listed_with_ticket_passes (): bool = let
  val dir = "build/pin-audit-tests/issue-listed"
  val () = _fresh(dir)
  val () = _plant(dir, "own")
  val () = _fill(dir, "own", "check.yml", "templates/check.yml", "0123456789abcdef0123456789abcdef01234567", "repository-prototype main 0123456", "17", ~1)
  val () = _put(dir, "own", ".github/ISSUE_TEMPLATE/", "bug.md", "---\nname: Bug\n---\n")
  val () = _commit(dir, "own")
  val () = _names(dir, "own\n")
  val () = _allow(dir, "own/.github/ISSUE_TEMPLATE/bug.md", "---\nname: Bug\n---\n", "", "own#1")
in _judge(dir, 0, ".github/ISSUE_TEMPLATE/bug.md: pass, its sha256 is the current hash of tools/pin-audit/allowlist.txt line 1", "1 passed by an allowlisted hash", "", "::error") end

(* ... and the same listing without a ticket comment fails: the entry is a failure of the allowlist and lists nothing *)
fn test_issue_template_listed_without_ticket_fails (): bool = let
  val dir = "build/pin-audit-tests/issue-listed-no-ticket"
  val () = _fresh(dir)
  val () = _plant(dir, "own")
  val () = _fill(dir, "own", "check.yml", "templates/check.yml", "0123456789abcdef0123456789abcdef01234567", "repository-prototype main 0123456", "17", ~1)
  val () = _put(dir, "own", ".github/ISSUE_TEMPLATE/", "bug.md", "---\nname: Bug\n---\n")
  val () = _commit(dir, "own")
  val () = _names(dir, "own\n")
  val () = _allow(dir, "own/.github/ISSUE_TEMPLATE/bug.md", "---\nname: Bug\n---\n", "", "")
in _judge(dir, 1, "::error title=pin audit::allowlist.txt line 1: it has no ticket comment", "own: .github/ISSUE_TEMPLATE/bug.md: not canonical", "1 entries, 1 failing", "bug.md: pass") end

(* The ticket of a repository whose issue template drifted shows the canonical one *)
fn test_issue_template_ticket_shows_canonical (): bool = let
  val dir = "build/pin-audit-tests/issue-ticket"
  val () = _fresh(dir)
  val () = _plant_with_issue_template(dir, "drift", 100)
  val judged = _judge_run(dir, _only_with_tickets("drift"), "GH_TOKEN=test-token", 1, "ticket created", "1 not canonical", "", "ticket updated")
  var canonical : $B.builder(0) = $B.create()
  val @(_, _) = read_constant("templates/ISSUE_TEMPLATE/ticket.md", canonical)
  val @(canonical_array, canonical_len) = $B.to_arr(canonical)
  val @(canonical_frozen, canonical_view) = $A.freeze<byte>(canonical_array)
  var expected : $B.sized_rope = $B.sized_rope_create()
  val () = _expect_start(expected)
  val () = $B.sized_rope_bput(expected, "## `.github/ISSUE_TEMPLATE/ticket.md`\n\nThe audit compares bytes: the file is exactly this text.\n\n```\n")
  val () = $B.sized_rope_copy(expected, canonical_view, 0, canonical_len)
  val () = $B.sized_rope_bput(expected, "```\n\n")
  val () = $A.drop<byte>(canonical_frozen, canonical_view)
  val () = $A.free<byte>($A.thaw<byte>(canonical_frozen))
  val () = _expect_end(expected, "drift")
  val body = _body_is(dir, "drift", expected)
in judged && body end

(* ============================================================
   canonical-files: pin_audit --check (bats-lang/repository-prototype#603)
   ============================================================ *)

(* A file of the case's directory (a relative path), as written *)
fn _put_raw {dir_len,rel_len,content_len:nat | dir_len < 200; rel_len < 200; content_len < 100000} (dir: string dir_len, rel: string rel_len, content: string content_len): void = let
  var text : $B.sized_rope = $B.sized_rope_create()
  val () = $B.sized_rope_bput(text, content)
  val _ = write_rope(join_path3(dir, "/", rel), text)
in () end

(* The list of the changed paths of the case, as the workflow writes it: one path on each line *)
fn _changes {dir_len,content_len:nat | dir_len < 200; content_len < 100000} (dir: string dir_len, content: string content_len): void = let
  var text : $B.sized_rope = $B.sized_rope_create()
  val () = $B.sized_rope_bput(text, content)
  val _ = write_rope(join_path3(dir, "/", "changes.txt"), text)
in () end

(* `--check <repository> <head directory> changes.txt`: the head is the planted repository's working tree *)
fn _check_options {repository_len,head_len:nat | repository_len < 100; head_len < 100} (repository: string repository_len, head: string head_len): $L.listv($P.arg_entry) =
  $L.list_vt_cons(arg_text("--check"), $L.list_vt_cons(arg_text(repository), args2(arg_text(head), arg_text("changes.txt"))))

(* A changed file that is neither a template nor listed is refused with its sha256 and the entry to add *)
fn test_check_non_canonical_changed_file_is_refused (): bool = let
  val dir = "build/pin-audit-tests/check-refused"
  val () = _fresh(dir)
  val () = _plant(dir, "bespoke")
  val () = _workflow(dir, "bespoke", "own.yml", "name: own\non: push\n")
  val () = _changes(dir, ".github/workflows/own.yml\n")
in _judge_run(dir, _check_options("bespoke", "planted/bespoke.git"), "GH_TOKEN=", 1,
     "::error title=pin audit::bespoke: .github/workflows/own.yml: not canonical: its sha256 c827200992319731f2099c53f3a4e356dba9163637f3494c3a0af6ae48499340 is not listed",
     "   bespoke/.github/workflows/own.yml c827200992319731f2099c53f3a4e356dba9163637f3494c3a0af6ae48499340 # <repository>#",
     "1 changed workflow or issue-template files: 0 passed by an allowlisted hash, 0 passed by a template, 1 not canonical", "pass, its") end

(* ... a file listed with its old hash gets the line with the new hash as the next one, the comment kept *)
fn test_check_listed_file_changed_gets_the_next_hash_line (): bool = let
  val dir = "build/pin-audit-tests/check-next-line"
  val () = _fresh(dir)
  val () = _plant(dir, "bespoke")
  val () = _workflow(dir, "bespoke", "own.yml", "name: next\non: push\n")
  val () = _changes(dir, ".github/workflows/own.yml\n")
  val () = _allow(dir, "bespoke/.github/workflows/own.yml", "name: own\non: push\n", "", "bespoke#1")
in _judge_run(dir, _check_options("bespoke", "planted/bespoke.git"), "GH_TOKEN=", 1,
     "not canonical: its sha256 0622510f36059d31967295fa89aac42a499d125f130e228fb20e9f75875173c3 is not listed",
     "   bespoke/.github/workflows/own.yml c827200992319731f2099c53f3a4e356dba9163637f3494c3a0af6ae48499340 0622510f36059d31967295fa89aac42a499d125f130e228fb20e9f75875173c3 # bespoke#1\n",
     "1 not canonical", "<repository>#") end

(* ... one listed with two hashes, neither the file's, gets the line without the first hash (a third is not an entry) *)
fn test_check_third_hash_is_refused_and_the_first_dropped (): bool = let
  val dir = "build/pin-audit-tests/check-third"
  val () = _fresh(dir)
  val () = _plant(dir, "bespoke")
  val () = _workflow(dir, "bespoke", "own.yml", "name: third\non: push\n")
  val () = _changes(dir, ".github/workflows/own.yml\n")
  val () = _allow(dir, "bespoke/.github/workflows/own.yml", "name: own\non: push\n", "name: next\non: push\n", "bespoke#1")
in _judge_run(dir, _check_options("bespoke", "planted/bespoke.git"), "GH_TOKEN=", 1,
     "not canonical: its sha256 8b01d26399fcc47e52fc740101c2c74a75e369a560dd98ff5dda22de0289ce28 is not listed",
     "   bespoke/.github/workflows/own.yml 0622510f36059d31967295fa89aac42a499d125f130e228fb20e9f75875173c3 8b01d26399fcc47e52fc740101c2c74a75e369a560dd98ff5dda22de0289ce28 # bespoke#1\n",
     "1 not canonical", "bespoke/.github/workflows/own.yml c827") end

(* A changed file whose next hash is listed passes *)
fn test_check_next_hash_passes (): bool = let
  val dir = "build/pin-audit-tests/check-next"
  val () = _fresh(dir)
  val () = _plant(dir, "bespoke")
  val () = _workflow(dir, "bespoke", "own.yml", "name: next\non: push\n")
  val () = _changes(dir, ".github/workflows/own.yml\n")
  val () = _allow(dir, "bespoke/.github/workflows/own.yml", "name: own\non: push\n", "name: next\non: push\n", "bespoke#1")
in _judge_run(dir, _check_options("bespoke", "planted/bespoke.git"), "GH_TOKEN=", 0,
     "own.yml: pass, its sha256 is the next hash of tools/pin-audit/allowlist.txt line 1", "1 passed by an allowlisted hash", "", "::error") end

(* ... and one whose current hash is listed *)
fn test_check_current_hash_passes (): bool = let
  val dir = "build/pin-audit-tests/check-current"
  val () = _fresh(dir)
  val () = _plant(dir, "bespoke")
  val () = _workflow(dir, "bespoke", "own.yml", "name: own\non: push\n")
  val () = _changes(dir, ".github/workflows/own.yml\n")
  val () = _allow(dir, "bespoke/.github/workflows/own.yml", "name: own\non: push\n", "name: next\non: push\n", "bespoke#1")
in _judge_run(dir, _check_options("bespoke", "planted/bespoke.git"), "GH_TOKEN=", 0,
     "own.yml: pass, its sha256 is the current hash of tools/pin-audit/allowlist.txt line 1", "1 passed by an allowlisted hash", "", "::error") end

(* A changed file equal to a template with its holes filled passes *)
fn test_check_template_equal_passes (): bool = let
  val dir = "build/pin-audit-tests/check-template"
  val () = _fresh(dir)
  val () = _plant(dir, "ok")
  val () = _fill(dir, "ok", "check.yml", "templates/check.yml", "0123456789abcdef0123456789abcdef01234567", "repository-prototype main 0123456", "17", ~1)
  val () = _changes(dir, ".github/workflows/check.yml\n")
in _judge_run(dir, _check_options("ok", "planted/ok.git"), "GH_TOKEN=", 0,
     ".github/workflows/check.yml: pass, equal to the template check.yml with its holes filled", "1 passed by a template", "", "::error") end

(* text[at, len) written to out with every pin moved (repository-prototype#1243, keyword: quire main): the 40 digits after `@` or
   `-ref: ` become commit, and the rest of the line after ` # ` behind them becomes comment; the byte at place mutate becomes `~`
   (~1 changes none). A commit named elsewhere (in a comment) is no pin and stays. *)
fun _repin_loop {l:agz}{len:nat | len <= 524288}{at:nat | at <= len}{commit_len,comment_len:nat} .<len - at>.
  (text: !$A.borrow(byte, l, 524288), len: int len, at: int at, out: !$B.sized_rope,
   commit: string commit_len, comment: string comment_len, mutate: int): void =
  if at >= len then ()
  else let
    val after_at = lit_step(text, len, at, "@")
    val after_ref = lit_step(text, len, at, "-ref: ")
    val digits = (if after_at >= 0 then after_at else after_ref): [p:int | p < 0 || (p > at && p <= len)] int p
    val pin_end = (if digits >= 0 then hex_step(text, len, digits, 40) else ~1): [p:int | p < 0 || (p > at && p <= len)] int p
  in
    if pin_end >= 0 then let
      val () = (if after_at >= 0 then $B.sized_rope_bput(out, "@") else $B.sized_rope_bput(out, "-ref: ")): void
      val () = $B.sized_rope_bput(out, commit)
      val comment_at = lit_step(text, len, pin_end, " # ")
    in
      if comment_at >= 0 then let
        val () = $B.sized_rope_bput(out, " # ")
        val () = $B.sized_rope_bput(out, comment)
      in _repin_loop(text, len, class_end(text, len, comment_at, Class_printable()), out, commit, comment, mutate) end
      else _repin_loop(text, len, pin_end, out, commit, comment, mutate)
    end
    else let
      val byte_value = byte2int0($A.read<byte>(text, at))
      val () = $B.sized_rope_put(out, $AR.low_byte(if at = mutate then 126 else byte_value))
    in _repin_loop(text, len, at + 1, out, commit, comment, mutate) end
  end

(* The copy of a repository main's workflow file (cases/<repository>-main/: quire 70a6831, pwa 18b7b24, relock-scratch ce051d7) as that file of the planted repository, its pins moved *)
fn _plant_main_file {dir_len,repository_len,file_len,commit_len,comment_len:nat | dir_len < 200; repository_len < 100; file_len < 300}
  (dir: string dir_len, repository: string repository_len, file: string file_len, commit: string commit_len, comment: string comment_len, mutate: int): void = let
  var path : $B.builder(0) = $B.create()
  val () = $B.bput(path, "cases/")
  val () = $B.bput(path, repository)
  val () = $B.bput(path, "-main/")
  val () = $B.bput(path, file)
  val @(path_array, path_len) = $B.to_arr(path)
  val @(path_frozen, path_view) = $A.freeze<byte>(path_array)
  var content : $B.builder(0) = $B.create()
  val @(_, _) = read_file(path_view, path_len, content)
  val () = $A.drop<byte>(path_frozen, path_view)
  val () = $A.free<byte>($A.thaw<byte>(path_frozen))
  val @(content_array, content_len) = $B.to_arr(content)
  val @(content_frozen, content_view) = $A.freeze<byte>(content_array)
  var text : $B.sized_rope = $B.sized_rope_create()
  val () = _repin_loop(content_view, content_len, 0, text, commit, comment, mutate)
  val () = $A.drop<byte>(content_frozen, content_view)
  val () = $A.free<byte>($A.thaw<byte>(content_frozen))
in _put_rope(dir, repository, ".github/workflows/", file, text) end

(* A case with this repository's own allowlist and quire's eight workflow files that the relock moves pins in, all of them changed *)
fn _plant_quire_main {dir_len,commit_len,comment_len:nat | dir_len < 200}
  (dir: string dir_len, commit: string commit_len, comment: string comment_len, mutate: int): void = let
  val () = _fresh(dir)
  val _ = run_ok("cp", args2(arg_text("allowlist.txt"), join_text2(dir, "/tools/pin-audit/allowlist.txt")))
  val () = _plant(dir, "quire")
  val () = _plant_main_file(dir, "quire", "check.yml", commit, comment, mutate)
  val () = _plant_main_file(dir, "quire", "deploy.yml", commit, comment, mutate)
  val () = _plant_main_file(dir, "quire", "mutation.yml", commit, comment, mutate)
  val () = _plant_main_file(dir, "quire", "plan-gate.yml", commit, comment, mutate)
  val () = _plant_main_file(dir, "quire", "relock.yml", commit, comment, mutate)
  val () = _plant_main_file(dir, "quire", "supersede.yml", commit, comment, mutate)
  val () = _plant_main_file(dir, "quire", "sync-identity.yml", commit, comment, mutate)
  val () = _plant_main_file(dir, "quire", "text-lint.yml", commit, comment, mutate)
in
  _changes(dir, ".github/workflows/check.yml\n.github/workflows/deploy.yml\n.github/workflows/mutation.yml\n.github/workflows/plan-gate.yml\n.github/workflows/relock.yml\n.github/workflows/supersede.yml\n.github/workflows/sync-identity.yml\n.github/workflows/text-lint.yml\n")
end

(* Quire's check-ready.yml, the plan gate in a workflow of its own (quire#1553), and check.yml without that job pass, and so does check.yml with it, quire's main, kept beside it for one cycle by the overlap rule, each by its own template's name *)
fn test_quire_check_ready_own_workflow_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-ready-own-workflow-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "check.yml", "templates/check-quire-check-ready-own-workflow.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _fill(dir, "new-form", "check-ready.yml", "templates/check-ready-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "check.yml", "templates/check-quire-comments-stripped.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nold-form\n")
in _judge(dir, 0, ".github/workflows/check-ready.yml: pass, equal to the template check-ready-quire.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-check-ready-own-workflow.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-comments-stripped.yml", "::error") end

(* The nearest refused inputs for the two new forms: one byte changed inside each file is not canonical *)
fn test_quire_check_ready_own_workflow_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-ready-own-workflow-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-check-ready-own-workflow.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", 5)
  val () = _fill(dir, "changed", "check-ready.yml", "templates/check-ready-quire.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "::error title=pin audit::changed: .github/workflows/check-ready.yml: not canonical", "2 not canonical", "pass, equal") end

(* Quire's check.yml that tests tools/test-books and builds its command for the specs (quire#1623) passes, and so does check.yml without the two steps, quire's main, kept beside it for one cycle by the overlap rule, each by its own template's name *)
fn test_quire_check_test_books_forms_pass (): bool = let
  val dir = "build/pin-audit-tests/quire-check-test-books-forms"
  val () = _fresh(dir)
  val () = _plant(dir, "new-form")
  val () = _fill(dir, "new-form", "check.yml", "templates/check-quire-test-books.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _plant(dir, "old-form")
  val () = _fill(dir, "old-form", "check.yml", "templates/check-quire-check-ready-own-workflow.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", ~1)
  val () = _commit(dir, "new-form")
  val () = _commit(dir, "old-form")
  val () = _names(dir, "new-form\nold-form\n")
in _judge(dir, 0, ".github/workflows/check.yml: pass, equal to the template check-quire-test-books.yml", ".github/workflows/check.yml: pass, equal to the template check-quire-check-ready-own-workflow.yml", "0 not canonical", "::error") end

(* The nearest refused input for the new form: one byte changed inside it is not canonical *)
fn test_quire_check_test_books_one_byte_changed_fails (): bool = let
  val dir = "build/pin-audit-tests/quire-check-test-books-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "changed")
  val () = _fill(dir, "changed", "check.yml", "templates/check-quire-test-books.yml", "89abcdef0123456789abcdef0123456789abcdef", "v1.0.0", "7", 5)
  val () = _commit(dir, "changed")
  val () = _names(dir, "changed\n")
in _judge(dir, 1, "::error title=pin audit::changed: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* A relock of quire that moves only pins passes with no allowlist line (repository-prototype#1243): quire main's files with every pin
   at another commit pass, each by a template and none by a hash *)
fn test_check_quire_main_with_moved_pins_passes (): bool = let
  val dir = "build/pin-audit-tests/check-quire-main-moved"
  val () = _plant_quire_main(dir, "0123456789abcdef0123456789abcdef01234567", "bats main 0123456", ~1)
in _judge_run(dir, _check_options("quire", "planted/quire.git"), "GH_TOKEN=", 0,
     ".github/workflows/check.yml: pass, equal to the template check-quire-comments-stripped.yml with its holes filled",
     "0 passed by an allowlisted hash, 8 passed by a template, 0 not canonical", "", "::error") end

(* ... and with one byte that is no pin changed (offset 5 of each file) every one of them is refused *)
fn test_check_quire_main_one_byte_changed_is_refused (): bool = let
  val dir = "build/pin-audit-tests/check-quire-main-changed"
  val () = _plant_quire_main(dir, "0123456789abcdef0123456789abcdef01234567", "bats main 0123456", 5)
in _judge_run(dir, _check_options("quire", "planted/quire.git"), "GH_TOKEN=", 1,
     "::error title=pin audit::quire: .github/workflows/check.yml: not canonical",
     "0 passed by an allowlisted hash, 0 passed by a template, 8 not canonical", "", "pass, equal") end

(* A case with this repository's own allowlist and pwa main's android.yml, the one file changed *)
fn _plant_pwa_android {dir_len,commit_len,comment_len:nat | dir_len < 200}
  (dir: string dir_len, commit: string commit_len, comment: string comment_len, mutate: int): void = let
  val () = _fresh(dir)
  val _ = run_ok("cp", args2(arg_text("allowlist.txt"), join_text2(dir, "/tools/pin-audit/allowlist.txt")))
  val () = _plant(dir, "pwa")
  val () = _plant_main_file(dir, "pwa", "android.yml", commit, comment, mutate)
in _changes(dir, ".github/workflows/android.yml\n") end

(* A relock of pwa that moves only pins passes with no allowlist line (repository-prototype#1281): pwa main's android.yml with
   every `uses:` commit and comment moved passes by its template, not by a hash *)
fn test_check_pwa_android_with_moved_pins_passes (): bool = let
  val dir = "build/pin-audit-tests/check-pwa-android-moved"
  val () = _plant_pwa_android(dir, "0123456789abcdef0123456789abcdef01234567", "v3.1.0", ~1)
in _judge_run(dir, _check_options("pwa", "planted/pwa.git"), "GH_TOKEN=", 0,
     ".github/workflows/android.yml: pass, equal to the template android.yml with its holes filled",
     "0 passed by an allowlisted hash, 1 passed by a template, 0 not canonical", "", "::error") end

(* ... and with one byte that is no pin changed (offset 5, inside the first comment) it is refused *)
fn test_check_pwa_android_one_byte_changed_is_refused (): bool = let
  val dir = "build/pin-audit-tests/check-pwa-android-changed"
  val () = _plant_pwa_android(dir, "0123456789abcdef0123456789abcdef01234567", "v3.1.0", 5)
in _judge_run(dir, _check_options("pwa", "planted/pwa.git"), "GH_TOKEN=", 1,
     "::error title=pin audit::pwa: .github/workflows/android.yml: not canonical",
     "0 passed by an allowlisted hash, 0 passed by a template, 1 not canonical", "", "pass, equal") end

(* A case with this repository's own allowlist and pwa main's play-release.yml, the one file changed *)
fn _plant_pwa_play_release {dir_len,commit_len,comment_len:nat | dir_len < 200}
  (dir: string dir_len, commit: string commit_len, comment: string comment_len, mutate: int): void = let
  val () = _fresh(dir)
  val _ = run_ok("cp", args2(arg_text("allowlist.txt"), join_text2(dir, "/tools/pin-audit/allowlist.txt")))
  val () = _plant(dir, "pwa")
  val () = _plant_main_file(dir, "pwa", "play-release.yml", commit, comment, mutate)
in _changes(dir, ".github/workflows/play-release.yml\n") end

(* A relock of pwa that moves only pins passes with no allowlist line (repository-prototype#1276): pwa main's play-release.yml with
   every `uses:` commit and comment moved passes by its template, not by a hash *)
fn test_check_pwa_play_release_with_moved_pins_passes (): bool = let
  val dir = "build/pin-audit-tests/check-pwa-play-release-moved"
  val () = _plant_pwa_play_release(dir, "0123456789abcdef0123456789abcdef01234567", "v3.1.0", ~1)
in _judge_run(dir, _check_options("pwa", "planted/pwa.git"), "GH_TOKEN=", 0,
     ".github/workflows/play-release.yml: pass, equal to the template play-release.yml with its holes filled",
     "0 passed by an allowlisted hash, 1 passed by a template, 0 not canonical", "", "::error") end

(* ... and with one byte that is no pin changed (offset 5, inside the first comment) it is refused *)
fn test_check_pwa_play_release_one_byte_changed_is_refused (): bool = let
  val dir = "build/pin-audit-tests/check-pwa-play-release-changed"
  val () = _plant_pwa_play_release(dir, "0123456789abcdef0123456789abcdef01234567", "v3.1.0", 5)
in _judge_run(dir, _check_options("pwa", "planted/pwa.git"), "GH_TOKEN=", 1,
     "::error title=pin audit::pwa: .github/workflows/play-release.yml: not canonical",
     "0 passed by an allowlisted hash, 0 passed by a template, 1 not canonical", "", "pass, equal") end

(* A case with this repository's own allowlist and relock-scratch main's check.yml, the one file changed *)
fn _plant_relock_scratch_check {dir_len,commit_len,comment_len:nat | dir_len < 200}
  (dir: string dir_len, commit: string commit_len, comment: string comment_len, mutate: int): void = let
  val () = _fresh(dir)
  val _ = run_ok("cp", args2(arg_text("allowlist.txt"), join_text2(dir, "/tools/pin-audit/allowlist.txt")))
  val () = _plant(dir, "relock-scratch")
  val () = _plant_main_file(dir, "relock-scratch", "check.yml", commit, comment, mutate)
in _changes(dir, ".github/workflows/check.yml\n") end

(* A relock of relock-scratch that moves only pins passes with no allowlist line (repository-prototype#1278): relock-scratch main's
   check.yml with every `uses:` commit and comment moved passes by its template, not by a hash *)
fn test_check_relock_scratch_check_with_moved_pins_passes (): bool = let
  val dir = "build/pin-audit-tests/check-relock-scratch-moved"
  val () = _plant_relock_scratch_check(dir, "0123456789abcdef0123456789abcdef01234567", "v3.1.0", ~1)
in _judge_run(dir, _check_options("relock-scratch", "planted/relock-scratch.git"), "GH_TOKEN=", 0,
     ".github/workflows/check.yml: pass, equal to the template check-relock-scratch.yml with its holes filled",
     "0 passed by an allowlisted hash, 1 passed by a template, 0 not canonical", "", "::error") end

(* ... and with one byte that is no pin changed (offset 5, inside the first comment) it is refused *)
fn test_check_relock_scratch_check_one_byte_changed_is_refused (): bool = let
  val dir = "build/pin-audit-tests/check-relock-scratch-changed"
  val () = _plant_relock_scratch_check(dir, "0123456789abcdef0123456789abcdef01234567", "v3.1.0", 5)
in _judge_run(dir, _check_options("relock-scratch", "planted/relock-scratch.git"), "GH_TOKEN=", 1,
     "::error title=pin audit::relock-scratch: .github/workflows/check.yml: not canonical",
     "0 passed by an allowlisted hash, 0 passed by a template, 1 not canonical", "", "pass, equal") end

(* ============================================================
   A listed file whose pins moved (bats-lang/repository-prototype#1284, keyword: pin-audit blanked pins)
   ============================================================ *)

(* A case with one changed file, own.yml, that has a pinned action, a pinned reusable
   workflow and a pinned action whose comment has a comma, a # and parentheses. Each pinned
   line ends in the text given. The allowlist lists the file with each pin blanked: the commit as 40
   zeros, the comment as one 0. *)
fn _plant_listed_pins {dir_len,first_len,second_len,third_len,script_len:nat | dir_len < 200; first_len < 1000; second_len < 1000; third_len < 1000; script_len < 1000}
  (dir: string dir_len, first: string first_len, second: string second_len, third: string third_len, script: string script_len): void = let
  val () = _fresh(dir)
  val () = _plant(dir, "bespoke")
  var text : $B.sized_rope = $B.sized_rope_create()
  val () = $B.sized_rope_bput(text, "name: own\non: push\njobs:\n  one:\n    steps:\n      - uses: actions/checkout@")
  val () = $B.sized_rope_bput(text, first)
  val () = $B.sized_rope_bput(text, "\n      - name: Set up\n        uses: bats-lang/bats/.github/actions/setup@")
  val () = $B.sized_rope_bput(text, third)
  val () = $B.sized_rope_bput(text, "\n      - run: ")
  val () = $B.sized_rope_bput(text, script)
  val () = $B.sized_rope_bput(text, "\n  two:\n    uses: bats-lang/pwa/.github/workflows/hunt.yml@")
  val () = $B.sized_rope_bput(text, second)
  val () = $B.sized_rope_bput(text, "\n")
  val () = _put_rope(dir, "bespoke", ".github/workflows/", "own.yml", text)
  val () = _changes(dir, ".github/workflows/own.yml\n")
in
  _allow(dir, "bespoke/.github/workflows/own.yml", "name: own\non: push\njobs:\n  one:\n    steps:\n      - uses: actions/checkout@0000000000000000000000000000000000000000 # 0\n      - name: Set up\n        uses: bats-lang/bats/.github/actions/setup@0000000000000000000000000000000000000000 # 0\n      - run: true 678ecb32ccab6a10bff3061dc7a6c6468d2b323d\n  two:\n    uses: bats-lang/pwa/.github/workflows/hunt.yml@0000000000000000000000000000000000000000 # 0\n", "", "bespoke#1")
end

(* The listed file with one set of pins passes by its hash *)
fn test_check_listed_file_with_pins_passes (): bool = let
  val dir = "build/pin-audit-tests/check-listed-pins"
  val () = _plant_listed_pins(dir, "0123456789abcdef0123456789abcdef01234567 # v7.0.1", "0123456789abcdef0123456789abcdef01234567 # pwa main 0123456", "0123456789abcdef0123456789abcdef01234567 # bats main, PR #287 (bats has no version tags)", "true 678ecb32ccab6a10bff3061dc7a6c6468d2b323d")
in _judge_run(dir, _check_options("bespoke", "planted/bespoke.git"), "GH_TOKEN=", 0,
     "own.yml: pass, its sha256 is the current hash of tools/pin-audit/allowlist.txt line 1", "1 passed by an allowlisted hash", "", "::error") end

(* ... and, by the same allowlist line, with every commit and comment moved, as a relock moves them *)
fn test_check_listed_file_with_moved_pins_passes (): bool = let
  val dir = "build/pin-audit-tests/check-listed-pins-moved"
  val () = _plant_listed_pins(dir, "89abcdef0123456789abcdef0123456789abcdef # v8.1.0", "fedcba9876543210fedcba9876543210fedcba98 # pwa main fedcba9", "1e31de5234b9f8995739874a8ce0492dc87873e2 # bats main 1e31de5", "true 678ecb32ccab6a10bff3061dc7a6c6468d2b323d")
in _judge_run(dir, _check_options("bespoke", "planted/bespoke.git"), "GH_TOKEN=", 0,
     "own.yml: pass, its sha256 is the current hash of tools/pin-audit/allowlist.txt line 1", "1 passed by an allowlisted hash", "", "::error") end

(* The weekly audit judges a listed file by the same rule as the check *)
fn test_listed_file_with_moved_pins_passes_the_audit (): bool = let
  val dir = "build/pin-audit-tests/listed-pins-moved"
  val () = _plant_listed_pins(dir, "89abcdef0123456789abcdef0123456789abcdef # v8.1.0", "fedcba9876543210fedcba9876543210fedcba98 # pwa main fedcba9", "1e31de5234b9f8995739874a8ce0492dc87873e2 # bats main 1e31de5", "true 678ecb32ccab6a10bff3061dc7a6c6468d2b323d")
  val () = _commit(dir, "bespoke")
  val () = _names(dir, "bespoke\n")
in _judge(dir, 0, "own.yml: pass, its sha256 is the current hash of tools/pin-audit/allowlist.txt line 1", "1 passed by an allowlisted hash", "", "::error") end

(* A listed file whose pins did not move but with another byte changed is refused *)
fn test_check_listed_file_with_pins_other_byte_changed_is_refused (): bool = let
  val dir = "build/pin-audit-tests/check-listed-pins-byte"
  val () = _plant_listed_pins(dir, "0123456789abcdef0123456789abcdef01234567 # v7.0.1", "0123456789abcdef0123456789abcdef01234567 # pwa main 0123456", "0123456789abcdef0123456789abcdef01234567 # v1", "trud 678ecb32ccab6a10bff3061dc7a6c6468d2b323d")
in _judge_run(dir, _check_options("bespoke", "planted/bespoke.git"), "GH_TOKEN=", 1,
     "bespoke: .github/workflows/own.yml: not canonical: its sha256 ", "0 passed by an allowlisted hash, 0 passed by a template, 1 not canonical", "", "pass, its") end

(* A commit that is not in a pinned `uses:` line is compared: it is no pin of this rule *)
fn test_check_listed_file_with_other_commit_changed_is_refused (): bool = let
  val dir = "build/pin-audit-tests/check-listed-pins-other-commit"
  val () = _plant_listed_pins(dir, "0123456789abcdef0123456789abcdef01234567 # v7.0.1", "0123456789abcdef0123456789abcdef01234567 # pwa main 0123456", "0123456789abcdef0123456789abcdef01234567 # v1", "true 778ecb32ccab6a10bff3061dc7a6c6468d2b323d")
in _judge_run(dir, _check_options("bespoke", "planted/bespoke.git"), "GH_TOKEN=", 1,
     "bespoke: .github/workflows/own.yml: not canonical: its sha256 ", "1 not canonical", "", "pass, its") end

(* A pin that became a tag is refused: only 40 lowercase hexadecimal digits are blanked *)
fn test_check_listed_file_with_a_tag_for_a_pin_is_refused (): bool = let
  val dir = "build/pin-audit-tests/check-listed-pins-tag"
  val () = _plant_listed_pins(dir, "v7.0.1 # v7.0.1", "0123456789abcdef0123456789abcdef01234567 # pwa main 0123456", "0123456789abcdef0123456789abcdef01234567 # v1", "true 678ecb32ccab6a10bff3061dc7a6c6468d2b323d")
in _judge_run(dir, _check_options("bespoke", "planted/bespoke.git"), "GH_TOKEN=", 1,
     "bespoke: .github/workflows/own.yml: not canonical: its sha256 ", "1 not canonical", "", "pass, its") end

(* So is a commit one digit too long *)
fn test_check_listed_file_with_a_longer_commit_is_refused (): bool = let
  val dir = "build/pin-audit-tests/check-listed-pins-longer"
  val () = _plant_listed_pins(dir, "0123456789abcdef0123456789abcdef01234567 # v7.0.1", "0123456789abcdef0123456789abcdef012345678 # pwa main 0123456", "0123456789abcdef0123456789abcdef01234567 # v1", "true 678ecb32ccab6a10bff3061dc7a6c6468d2b323d")
in _judge_run(dir, _check_options("bespoke", "planted/bespoke.git"), "GH_TOKEN=", 1,
     "bespoke: .github/workflows/own.yml: not canonical: its sha256 ", "1 not canonical", "", "pass, its") end

(* A comment with a character a shell reads ($) is compared, not blanked: the line may stand in a script *)
fn test_check_listed_file_with_a_shell_comment_is_refused (): bool = let
  val dir = "build/pin-audit-tests/check-listed-pins-shell"
  val () = _plant_listed_pins(dir, "0123456789abcdef0123456789abcdef01234567 # $(id)", "0123456789abcdef0123456789abcdef01234567 # pwa main 0123456", "0123456789abcdef0123456789abcdef01234567 # v1", "true 678ecb32ccab6a10bff3061dc7a6c6468d2b323d")
in _judge_run(dir, _check_options("bespoke", "planted/bespoke.git"), "GH_TOKEN=", 1,
     "bespoke: .github/workflows/own.yml: not canonical: its sha256 ", "1 not canonical", "", "pass, its") end

(* A pin whose comment went is refused, since bats check-pins wants one: with and without are two lines *)
fn test_check_listed_file_with_a_comment_dropped_is_refused (): bool = let
  val dir = "build/pin-audit-tests/check-listed-pins-no-comment"
  val () = _plant_listed_pins(dir, "0123456789abcdef0123456789abcdef01234567", "0123456789abcdef0123456789abcdef01234567 # pwa main 0123456", "0123456789abcdef0123456789abcdef01234567 # v1", "true 678ecb32ccab6a10bff3061dc7a6c6468d2b323d")
in _judge_run(dir, _check_options("bespoke", "planted/bespoke.git"), "GH_TOKEN=", 1,
     "bespoke: .github/workflows/own.yml: not canonical: its sha256 ", "1 not canonical", "", "pass, its") end

(* A listed file whose pin has no comment passes with another commit, and when the pinned line is the last one and has no newline *)
fn test_check_listed_file_with_a_moved_pin_without_comment_passes (): bool = let
  val dir = "build/pin-audit-tests/check-listed-pins-bare"
  val () = _fresh(dir)
  val () = _plant(dir, "bespoke")
  val () = _workflow(dir, "bespoke", "own.yml", "name: own\njobs:\n  one:\n    uses: bats-lang/pwa/.github/workflows/hunt.yml@fedcba9876543210fedcba9876543210fedcba98")
  val () = _changes(dir, ".github/workflows/own.yml\n")
  val () = _allow(dir, "bespoke/.github/workflows/own.yml", "name: own\njobs:\n  one:\n    uses: bats-lang/pwa/.github/workflows/hunt.yml@0000000000000000000000000000000000000000", "", "bespoke#1")
in _judge_run(dir, _check_options("bespoke", "planted/bespoke.git"), "GH_TOKEN=", 0,
     "own.yml: pass, its sha256 is the current hash of tools/pin-audit/allowlist.txt line 1", "1 passed by an allowlisted hash", "", "::error") end

(* ... the same file with one byte changed is refused *)
fn test_check_template_one_byte_changed_is_refused (): bool = let
  val dir = "build/pin-audit-tests/check-template-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "ok")
  val () = _fill(dir, "ok", "check.yml", "templates/check.yml", "0123456789abcdef0123456789abcdef01234567", "repository-prototype main 0123456", "17", 100)
  val () = _changes(dir, ".github/workflows/check.yml\n")
in _judge_run(dir, _check_options("ok", "planted/ok.git"), "GH_TOKEN=", 1,
     "::error title=pin audit::ok: .github/workflows/check.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* The caller template of this check, filled, passes by its own name *)
fn test_check_canonical_files_caller_passes (): bool = let
  val dir = "build/pin-audit-tests/check-caller"
  val () = _fresh(dir)
  val () = _plant(dir, "ok")
  val () = _fill(dir, "ok", "canonical-files.yml", "templates/canonical-files.yml", "0123456789abcdef0123456789abcdef01234567", "repository-prototype main 0123456", "17", ~1)
  val () = _changes(dir, ".github/workflows/canonical-files.yml\n")
in _judge_run(dir, _check_options("ok", "planted/ok.git"), "GH_TOKEN=", 0,
     ".github/workflows/canonical-files.yml: pass, equal to the template canonical-files.yml with its holes filled", "1 passed by a template", "", "::error") end

(* The caller of the recheck (bats-lang/repository-prototype#967, keyword: recheck own token), filled, passes by its own name *)
fn test_check_canonical_files_recheck_caller_passes (): bool = let
  val dir = "build/pin-audit-tests/check-recheck-caller"
  val () = _fresh(dir)
  val () = _plant(dir, "ok")
  val () = _fill(dir, "ok", "canonical-files-recheck.yml", "templates/canonical-files-recheck.yml", "0123456789abcdef0123456789abcdef01234567", "repository-prototype main 0123456", "17", ~1)
  val () = _changes(dir, ".github/workflows/canonical-files-recheck.yml\n")
in _judge_run(dir, _check_options("ok", "planted/ok.git"), "GH_TOKEN=", 0,
     ".github/workflows/canonical-files-recheck.yml: pass, equal to the template canonical-files-recheck.yml with its holes filled", "1 passed by a template", "", "::error") end

(* A fixture's scratch caller of text-lint-check.yml (bats-lang/repository-prototype#805, keyword: text-lint scratch):
   relock-scratch#64's scratch-803-text-lint.yml, byte for byte, passes by the template text-lint-scratch.yml *)
fn test_check_text_lint_scratch_passes (): bool = let
  val dir = "build/pin-audit-tests/check-text-lint-scratch"
  val () = _fresh(dir)
  val () = _plant(dir, "relock-scratch")
  val () = _workflow(dir, "relock-scratch", "scratch-803-text-lint.yml", "# The shared text-lint-check.yml of bats-lang/repository-prototype#803 at its head, on the default\n# branch of this repository, so that the run the default branch makes for a pull request is the real\n# one (bats-lang/repository-prototype#509, keyword: text-lint gated). The pull request it lints is\n# a pull request that changes a workflow file (the files come from git diff of a checkout).\nname: scratch-803-text-lint\n\non:\n  pull_request:\n    types: [opened, edited, synchronize, reopened]\n\npermissions:\n  contents: read\n  statuses: write\n\njobs:\n  text-lint:\n    uses: bats-lang/repository-prototype/.github/workflows/text-lint-check.yml@9a5c1f4bead803d43c21886b6c0e025bad5ae9bf # repository-prototype worker/803 9a5c1f4\n    with:\n      tools-ref: 9a5c1f4bead803d43c21886b6c0e025bad5ae9bf\n")
  val () = _changes(dir, ".github/workflows/scratch-803-text-lint.yml\n")
in _judge_run(dir, _check_options("relock-scratch", "planted/relock-scratch.git"), "GH_TOKEN=", 0,
     ".github/workflows/scratch-803-text-lint.yml: pass, equal to the template text-lint-scratch.yml with its holes filled", "1 passed by a template", "", "::error") end

(* ... and the form on pull_request_target (the file relock-scratch#64 put on its main) passes for one cycle by the old form (the overlap rule) *)
fn test_check_text_lint_scratch_old_form_passes (): bool = let
  val dir = "build/pin-audit-tests/check-text-lint-scratch-old"
  val () = _fresh(dir)
  val () = _plant(dir, "relock-scratch")
  val () = _workflow(dir, "relock-scratch", "scratch-803-text-lint.yml", "# The shared text-lint-check.yml of bats-lang/repository-prototype#803 at its head, on the default\n# branch of this repository, so that the run the default branch makes for a pull request is the real\n# one (bats-lang/repository-prototype#509, keyword: text-lint gated). The pull request it lints is\n# a pull request that changes a workflow file (the files come from git diff of a checkout).\nname: scratch-803-text-lint\n\non:\n  pull_request_target:\n    types: [opened, edited, synchronize, reopened]\n\npermissions:\n  contents: read\n  statuses: write\n\njobs:\n  text-lint:\n    uses: bats-lang/repository-prototype/.github/workflows/text-lint-check.yml@9a5c1f4bead803d43c21886b6c0e025bad5ae9bf # repository-prototype worker/803 9a5c1f4\n    with:\n      tools-ref: 9a5c1f4bead803d43c21886b6c0e025bad5ae9bf\n")
  val () = _changes(dir, ".github/workflows/scratch-803-text-lint.yml\n")
in _judge_run(dir, _check_options("relock-scratch", "planted/relock-scratch.git"), "GH_TOKEN=", 0,
     ".github/workflows/scratch-803-text-lint.yml: pass, equal to the template text-lint-scratch-before-pull-request.yml with its holes filled", "1 passed by a template", "", "::error") end

(* ... and with a fifth comment line it is refused: the four comment lines are part of the template *)
fn test_check_text_lint_scratch_fifth_comment_line_is_refused (): bool = let
  val dir = "build/pin-audit-tests/check-text-lint-scratch-five"
  val () = _fresh(dir)
  val () = _plant(dir, "relock-scratch")
  val () = _workflow(dir, "relock-scratch", "scratch-803-text-lint.yml", "# The shared text-lint-check.yml of bats-lang/repository-prototype#803 at its head, on the default\n# branch of this repository, so that the run the default branch makes for a pull request is the real\n# one (bats-lang/repository-prototype#509, keyword: text-lint gated). The pull request it lints is\n# a pull request that changes a workflow file\n# one more line (the files come from git diff of a checkout).\nname: scratch-803-text-lint\n\non:\n  pull_request:\n    types: [opened, edited, synchronize, reopened]\n\npermissions:\n  contents: read\n  statuses: write\n\njobs:\n  text-lint:\n    uses: bats-lang/repository-prototype/.github/workflows/text-lint-check.yml@9a5c1f4bead803d43c21886b6c0e025bad5ae9bf # repository-prototype worker/803 9a5c1f4\n    with:\n      tools-ref: 9a5c1f4bead803d43c21886b6c0e025bad5ae9bf\n")
  val () = _changes(dir, ".github/workflows/scratch-803-text-lint.yml\n")
in _judge_run(dir, _check_options("relock-scratch", "planted/relock-scratch.git"), "GH_TOKEN=", 1,
     "::error title=pin audit::relock-scratch: .github/workflows/scratch-803-text-lint.yml: not canonical", "1 not canonical", "", "pass, equal") end

(* ============================================================
   the relock brings a caller's file back to the template: pin_audit --refresh (bats-lang/repository-prototype#899)
   ============================================================ *)

(* `--refresh <repository> <head directory> <workflows directory>`: the files of the workflows directory are listed by the tool and
   rewritten *)
fn _refresh_options_in {repository_len,head_len,directory_len:nat | repository_len < 100; head_len < 100; directory_len < 100}
  (repository: string repository_len, head: string head_len, directory: string directory_len): $L.listv($P.arg_entry) =
  $L.list_vt_cons(arg_text("--refresh"), $L.list_vt_cons(arg_text(repository), args2(arg_text(head), arg_text(directory))))

fn _refresh_options {repository_len,head_len:nat | repository_len < 100; head_len < 100} (repository: string repository_len, head: string head_len): $L.listv($P.arg_entry) =
  _refresh_options_in(repository, head, ".github/workflows")

(* A file that equals an old form of a template is rewritten to the template that replaced it, with the holes the caller's own values:
   the commit and the comment stay, the trigger and the comment lines are the new form's; the next --check passes it by the new template *)
fn test_refresh_rewrites_an_old_form_to_the_template (): bool = let
  val dir = "build/pin-audit-tests/refresh-old-form"
  val () = _fresh(dir)
  val () = _plant(dir, "caller")
  val () = _fill(dir, "caller", "text-lint.yml", "templates/text-lint-before-pull-request.yml", "0123456789abcdef0123456789abcdef01234567", "repository-prototype main 0123456", "17", ~1)
  val () = _changes(dir, ".github/workflows/text-lint.yml\n")
  val refreshed = _judge_run(dir, _refresh_options("caller", "planted/caller.git"), "GH_TOKEN=", 0,
    ".github/workflows/text-lint.yml: rewritten, from the template text-lint-before-pull-request.yml to the template text-lint.yml",
    "1 files: 1 rewritten, 0 unchanged, 0 left alone", "", "::error")
  val checked = _judge_run(dir, _check_options("caller", "planted/caller.git"), "GH_TOKEN=", 0,
    ".github/workflows/text-lint.yml: pass, equal to the template text-lint.yml with its holes filled", "1 passed by a template", "", "::error")
in refreshed && checked end

(* bridge's review-gate.yml and review-gate-relay.yml as they stand (bats-lang/repository-prototype#910): the relock rewrites both to the new templates (successors.txt), which the next --check passes *)
fn test_refresh_rewrites_review_gate_old_forms (): bool = let
  val dir = "build/pin-audit-tests/refresh-review-gate"
  val () = _fresh(dir)
  val () = _plant(dir, "caller")
  val () = _fill(dir, "caller", "review-gate.yml", "templates/review-gate-before-pull-request.yml", "x", "x", "7", ~1)
  val () = _fill(dir, "caller", "review-gate-relay.yml", "templates/review-gate-relay-before-pull-request.yml", "x", "x", "7", ~1)
  val () = _changes(dir, ".github/workflows/review-gate.yml\n.github/workflows/review-gate-relay.yml\n")
  val refreshed = _judge_run(dir, _refresh_options("caller", "planted/caller.git"), "GH_TOKEN=", 0,
    ".github/workflows/review-gate.yml: rewritten, from the template review-gate-before-pull-request.yml to the template review-gate.yml",
    "2 files: 2 rewritten, 0 unchanged, 0 left alone",
    ".github/workflows/review-gate-relay.yml: rewritten, from the template review-gate-relay-before-pull-request.yml to the template review-gate-relay.yml", "::error")
  val checked = _judge_run(dir, _check_options("caller", "planted/caller.git"), "GH_TOKEN=", 0,
    ".github/workflows/review-gate.yml: pass, equal to the template review-gate.yml", "2 passed by a template",
    ".github/workflows/review-gate-relay.yml: pass, equal to the template review-gate-relay.yml with its holes filled", "::error")
in refreshed && checked end

(* text-lint.yml as #894 left it in every caller on pull_request (bats-lang/repository-prototype#895): it passes for one cycle as its
   own old form, and the relock rewrites it to the template whose comment says what GitHub documents of a Dependabot run's token, which --check passes *)
fn test_refresh_rewrites_text_lint_before_dependabot_token (): bool = let
  val dir = "build/pin-audit-tests/refresh-dependabot-token"
  val () = _fresh(dir)
  val () = _plant(dir, "caller")
  val () = _fill(dir, "caller", "text-lint.yml", "templates/text-lint-before-dependabot-token.yml", "0123456789abcdef0123456789abcdef01234567", "repository-prototype main 0123456", "17", ~1)
  val () = _changes(dir, ".github/workflows/text-lint.yml\n")
  val before = _judge_run(dir, _check_options("caller", "planted/caller.git"), "GH_TOKEN=", 0,
    ".github/workflows/text-lint.yml: pass, equal to the template text-lint-before-dependabot-token.yml with its holes filled", "1 passed by a template", "", "::error")
  val refreshed = _judge_run(dir, _refresh_options("caller", "planted/caller.git"), "GH_TOKEN=", 0,
    ".github/workflows/text-lint.yml: rewritten, from the template text-lint-before-dependabot-token.yml to the template text-lint.yml",
    "1 files: 1 rewritten, 0 unchanged, 0 left alone", "", "::error")
  val checked = _judge_run(dir, _check_options("caller", "planted/caller.git"), "GH_TOKEN=", 0,
    ".github/workflows/text-lint.yml: pass, equal to the template text-lint.yml with its holes filled", "1 passed by a template", "", "::error")
in before && refreshed && checked end

(* text-lint.yml with the three comment lines about pull_request (bats-lang/repository-prototype#1015): the template's header is five
   lines, the most quire's workflow-comment lint allows (bats-lang/quire#728), so the three lines are in the old form only *)
fn test_text_lint_template_header_is_five_lines (): bool =
  _file_judge("templates", "text-lint.yml", "(a reusable workflow cannot read its own).\nname: text-lint\n", "# It runs on pull_request, not pull_request_target")
  && _file_judge("templates", "text-lint-before-header-cut.yml", "# It runs on pull_request, not pull_request_target", "@@NOTHING@@")

(* ... and a caller that has the eight-line header passes for one cycle as the old form, then the relock rewrites it to the template, which --check passes *)
fn test_refresh_rewrites_text_lint_before_header_cut (): bool = let
  val dir = "build/pin-audit-tests/refresh-header-cut"
  val () = _fresh(dir)
  val () = _plant(dir, "caller")
  val () = _fill(dir, "caller", "text-lint.yml", "templates/text-lint-before-header-cut.yml", "0123456789abcdef0123456789abcdef01234567", "repository-prototype main 0123456", "17", ~1)
  val () = _changes(dir, ".github/workflows/text-lint.yml\n")
  val before = _judge_run(dir, _check_options("caller", "planted/caller.git"), "GH_TOKEN=", 0,
    ".github/workflows/text-lint.yml: pass, equal to the template text-lint-before-header-cut.yml with its holes filled", "1 passed by a template", "", "::error")
  val refreshed = _judge_run(dir, _refresh_options("caller", "planted/caller.git"), "GH_TOKEN=", 0,
    ".github/workflows/text-lint.yml: rewritten, from the template text-lint-before-header-cut.yml to the template text-lint.yml",
    "1 files: 1 rewritten, 0 unchanged, 0 left alone", "", "::error")
  val checked = _judge_run(dir, _check_options("caller", "planted/caller.git"), "GH_TOKEN=", 0,
    ".github/workflows/text-lint.yml: pass, equal to the template text-lint.yml with its holes filled", "1 passed by a template", "", "::error")
in before && refreshed && checked end

(* A file that is already the current template is left as it is, and so is a file that equals no template (a bespoke one) *)
fn test_refresh_leaves_the_current_form_and_a_bespoke_file (): bool = let
  val dir = "build/pin-audit-tests/refresh-current"
  val () = _fresh(dir)
  val () = _plant(dir, "caller")
  val () = _fill(dir, "caller", "text-lint.yml", "templates/text-lint.yml", "0123456789abcdef0123456789abcdef01234567", "repository-prototype main 0123456", "17", ~1)
  val () = _workflow(dir, "caller", "own.yml", "name: own\non: push\n")
in _judge_run(dir, _refresh_options("caller", "planted/caller.git"), "GH_TOKEN=", 0,
     ".github/workflows/text-lint.yml: unchanged, equal to the template text-lint.yml", ".github/workflows/own.yml: left alone, equal to no template",
     "2 files: 0 rewritten, 1 unchanged, 1 left alone", "::error") end

(* The argument of cmp: the file of the planted repository *)
fn _file_arg {dir_len,name_len,rel_len,file_len:nat | dir_len < 200; name_len < 100; rel_len < 300; file_len < 300}
  (dir: string dir_len, name: string name_len, rel: string rel_len, file: string file_len): $P.arg_entry = let
  var out : $B.builder(0) = $B.create()
  val () = $B.bput(out, dir)
  val () = $B.bput(out, "/planted/")
  val () = $B.bput(out, name)
  val () = $B.bput(out, ".git/")
  val () = $B.bput(out, rel)
  val () = $B.bput(out, file)
  val @(arr, k) = $B.to_arr(out)
in @(arr, k) end

(* The holes are matched by order, not by value (the review of #900): pwa's check.yml has ten holes with ten values of their own (each action
   its commit and its comment), and the refresh from the form before e2e-waits to check-pwa.yml gives each of the new template's holes the
   value of the old form's hole of the same order, so the result is byte for byte the new template filled with the same ten values. The
   caller has tests/e2e-waits, the path the new step names (#1039) *)
fn test_refresh_keeps_distinct_values_by_order (): bool = let
  val dir = "build/pin-audit-tests/refresh-distinct"
  val () = _fresh(dir)
  val () = _plant(dir, "caller")
  val () = _fill(dir, "caller", "check.yml", "templates/check-pwa-before-e2e-waits.yml", "x", "x", "7", ~2)
  val () = _put(dir, "caller", "tests/e2e-waits/", "bats.toml", "[package]\n")
  val () = _plant(dir, "expected")
  val () = _fill(dir, "expected", "check.yml", "templates/check-pwa.yml", "x", "x", "7", ~2)
  val refreshed = _judge_run(dir, _refresh_options("caller", "planted/caller.git"), "GH_TOKEN=", 0,
    ".github/workflows/check.yml: rewritten, from the template check-pwa-before-e2e-waits.yml to the template check-pwa.yml",
    "1 files: 1 rewritten, 0 unchanged, 0 left alone", "", "::error")
  val same = run_ok("cmp", args4(arg_text("-s"), arg_text("--"), _file_arg(dir, "caller", ".github/workflows/", "check.yml"),
    _file_arg(dir, "expected", ".github/workflows/", "check.yml")))
  val () = (if same then () else println! ("FAIL ", dir, ": the refreshed file is not the new template filled with the old form's ten values"))
in refreshed && same end

(* A form and a successor with not the same holes (the form before e2e-setup-shallow has four actions, check-pwa.yml five) are left as they
   are and said, whatever a line of successors.txt says: the fifth action has no value to take *)
fn test_refresh_leaves_a_form_with_fewer_holes (): bool = let
  val dir = "build/pin-audit-tests/refresh-fewer-holes"
  val () = _fresh(dir)
  val () = _plant(dir, "caller")
  val () = _fill(dir, "caller", "check.yml", "templates/check-pwa-before-e2e-setup-shallow.yml", "x", "x", "7", ~2)
  val () = _put_raw(dir, "tools/pin-audit/templates/successors.txt", "check-pwa-before-e2e-setup-shallow.yml check-pwa.yml\n")
in _judge_run(dir, _refresh_options("caller", "planted/caller.git"), "GH_TOKEN=", 0,
     ".github/workflows/check.yml: left alone, its form and its successor have not the same holes (kinds or number) in the same order",
     "1 files: 0 rewritten, 0 unchanged, 1 left alone", "", "rewritten, from") end

(* A successor that adds a step naming a path the caller's checkout has not is no move for that caller (bats-lang/repository-prototype#1039,
   keyword: relock refresh): pwa's check.yml in the form before e2e-waits, in a checkout with no tests/e2e-waits (pwa before pwa#361), is left
   as it is and said, whatever successors.txt says; rewritten, its next check fails at `cd tests/e2e-waits` (pwa#370) *)
fn test_refresh_leaves_a_caller_without_a_path_its_successor_names (): bool = let
  val dir = "build/pin-audit-tests/refresh-missing-path"
  val () = _fresh(dir)
  val () = _plant(dir, "caller")
  val () = _fill(dir, "caller", "check.yml", "templates/check-pwa-before-e2e-waits.yml", "x", "x", "7", ~2)
  val () = _plant(dir, "expected")
  val () = _fill(dir, "expected", "check.yml", "templates/check-pwa-before-e2e-waits.yml", "x", "x", "7", ~2)
  val left = _judge_run(dir, _refresh_options("caller", "planted/caller.git"), "GH_TOKEN=", 0,
    ".github/workflows/check.yml: left alone, its successor check-pwa.yml names tests/e2e-waits, which the checkout has not",
    "1 files: 0 rewritten, 0 unchanged, 1 left alone", "", "rewritten, from")
  val same = run_ok("cmp", args4(arg_text("-s"), arg_text("--"), _file_arg(dir, "caller", ".github/workflows/", "check.yml"),
    _file_arg(dir, "expected", ".github/workflows/", "check.yml")))
  val () = (if same then () else println! ("FAIL ", dir, ": the file of a caller without tests/e2e-waits was changed"))
in left && same end

(* The relock leaves quire's check.yml without the steps of tools/test-books as it is while quire has no tools/test-books (quire#1623): successors.txt names its successor, and a rewrite would fail at the first step in that directory *)
fn test_refresh_leaves_quire_without_test_books (): bool = let
  val dir = "build/pin-audit-tests/refresh-quire-test-books"
  val () = _fresh(dir)
  val () = _plant(dir, "caller")
  val () = _fill(dir, "caller", "check.yml", "templates/check-quire-check-ready-own-workflow.yml", "x", "x", "7", ~2)
in _judge_run(dir, _refresh_options("caller", "planted/caller.git"), "GH_TOKEN=", 0,
     ".github/workflows/check.yml: left alone, its successor check-quire-test-books.yml names tools/test-books, which the checkout has not",
     "1 files: 0 rewritten, 0 unchanged, 1 left alone", "", "rewritten, from") end

(* Every name of successors.txt is a template file: the refresh reads the list first, and a name that is not one fails it before any file is
   changed. The real list passes in each refresh test above (the case's templates directory is a copy of the real one, successors.txt too) *)
fn test_refresh_fails_for_a_successor_that_is_no_template (): bool = let
  val dir = "build/pin-audit-tests/refresh-bad-name"
  val () = _fresh(dir)
  val () = _plant(dir, "caller")
  val () = _fill(dir, "caller", "text-lint.yml", "templates/text-lint-before-pull-request.yml", "0123456789abcdef0123456789abcdef01234567", "repository-prototype main 0123456", "17", ~1)
  val () = _put_raw(dir, "tools/pin-audit/templates/successors.txt", "text-lint-before-pull-request.yml text-lint-nowhere.yml\n")
in _judge_run(dir, _refresh_options("caller", "planted/caller.git"), "GH_TOKEN=", 1,
     "::error title=pin audit::successors.txt: text-lint-nowhere.yml is not a template file", "", "", "rewritten, from") end


(* successors.txt that cannot be read fails the run, said: an empty list would call every file "unchanged" (the review of #900) *)
fn test_refresh_fails_for_a_missing_successors_list (): bool = let
  val dir = "build/pin-audit-tests/refresh-no-successors"
  val () = _fresh(dir)
  val () = _plant(dir, "caller")
  val () = _fill(dir, "caller", "text-lint.yml", "templates/text-lint-before-pull-request.yml", "0123456789abcdef0123456789abcdef01234567", "repository-prototype main 0123456", "17", ~1)
  val _ = run_ok("rm", args2(arg_text("-f"), join_text2(dir, "/tools/pin-audit/templates/successors.txt")))
in _judge_run(dir, _refresh_options("caller", "planted/caller.git"), "GH_TOKEN=", 1,
     "::error title=pin audit::tools/pin-audit/templates/successors.txt could not be read whole, so no file is refreshed", "", "", "unchanged, equal") end

(* A file of the workflows directory that cannot be read is a failure, said, not a deleted file (the files are listed from the directory) *)
fn test_refresh_fails_for_a_listed_file_that_cannot_be_read (): bool = let
  val dir = "build/pin-audit-tests/refresh-unreadable"
  val () = _fresh(dir)
  val () = _plant(dir, "caller")
  val () = _put(dir, "caller", ".github/workflows/broken.yml/", "inner.txt", "a directory named like a workflow\n")
in _judge_run(dir, _refresh_options("caller", "planted/caller.git"), "GH_TOKEN=", 1,
     ".github/workflows/broken.yml: failed, the file of the workflows directory could not be read", "1 files: 0 rewritten, 0 unchanged, 0 left alone, 1 failed", "", "not in the head") end

(* The root is chosen by the tool: a workflows directory under a path is judged under that path, and the workflow files above it are not read *)
fn test_refresh_judges_a_workflows_directory_under_a_path (): bool = let
  val dir = "build/pin-audit-tests/refresh-root"
  val () = _fresh(dir)
  val () = _plant(dir, "caller")
  val () = _put(dir, "caller", "sub/.github/workflows/", "own.yml", "name: own\non: push\n")
  val () = _workflow(dir, "caller", "top.yml", "name: top\non: push\n")
in _judge_run(dir, _refresh_options_in("caller", "planted/caller.git", "sub/.github/workflows"), "GH_TOKEN=", 0,
     ".github/workflows/own.yml: left alone, equal to no template", "1 files: 0 rewritten, 0 unchanged, 1 left alone, 0 failed", "", "top.yml") end

(* A directory that is not a .github/workflows is not refreshed, said *)
fn test_refresh_says_a_directory_that_is_no_workflows_directory (): bool = let
  val dir = "build/pin-audit-tests/refresh-not-workflows"
  val () = _fresh(dir)
  val () = _plant(dir, "caller")
  val () = _put(dir, "caller", "elsewhere/", "text-lint.yml", "name: x\n")
in _judge_run(dir, _refresh_options_in("caller", "planted/caller.git", "elsewhere"), "GH_TOKEN=", 0,
     "the workflows directory is not a .github/workflows, nothing is refreshed", "", "", "::error") end

(* Only the changed files are judged: a file of the head that is not canonical and not in the list is not read *)
fn test_check_unchanged_file_is_not_judged (): bool = let
  val dir = "build/pin-audit-tests/check-unchanged"
  val () = _fresh(dir)
  val () = _plant(dir, "ok")
  val () = _fill(dir, "ok", "check.yml", "templates/check.yml", "0123456789abcdef0123456789abcdef01234567", "repository-prototype main 0123456", "17", ~1)
  val () = _workflow(dir, "ok", "own.yml", "name: own\non: push\n")
  val () = _changes(dir, ".github/workflows/check.yml\n")
in _judge_run(dir, _check_options("ok", "planted/ok.git"), "GH_TOKEN=", 0,
     "1 changed workflow or issue-template files: 0 passed by an allowlisted hash, 1 passed by a template, 0 not canonical", "check.yml: pass", "", "own.yml") end

(* A changed file the head does not have (deleted) is not judged *)
fn test_check_deleted_file_is_not_judged (): bool = let
  val dir = "build/pin-audit-tests/check-deleted"
  val () = _fresh(dir)
  val () = _plant(dir, "ok")
  val () = _changes(dir, ".github/workflows/gone.yml\n")
in _judge_run(dir, _check_options("ok", "planted/ok.git"), "GH_TOKEN=", 0,
     ".github/workflows/gone.yml: not in the head (deleted or renamed away), not judged", "0 changed workflow or issue-template files", "", "::error") end

(* A path that is not a workflow or issue-template file of the repository itself is not judged, whatever the head holds there *)
fn test_check_other_paths_are_not_judged (): bool = let
  val dir = "build/pin-audit-tests/check-other"
  val () = _fresh(dir)
  val () = _plant(dir, "ok")
  val () = _put(dir, "ok", "", "README.md", "not a workflow\n")
  val () = _put(dir, "ok", ".github/workflows/sub/", "deep.yml", "name: deep\n")
  val () = _put(dir, "ok", ".github/workflows/", "notes.txt", "notes\n")
  val () = _changes(dir, "README.md\n.github/workflows/sub/deep.yml\n.github/workflows/notes.txt\n")
in _judge_run(dir, _check_options("ok", "planted/ok.git"), "GH_TOKEN=", 0,
     "0 changed workflow or issue-template files", "allowlist: 0 entries", "", "::error") end

(* A changed issue-template file is judged as the audit judges it: canonical passes, one byte changed is refused *)
fn test_check_issue_template_equal_passes (): bool = let
  val dir = "build/pin-audit-tests/check-issue-equal"
  val () = _fresh(dir)
  val () = _plant(dir, "tidy")
  val () = _issue_template(dir, "tidy", "ticket.md", ~1)
  val () = _changes(dir, ".github/ISSUE_TEMPLATE/ticket.md\n")
in _judge_run(dir, _check_options("tidy", "planted/tidy.git"), "GH_TOKEN=", 0,
     ".github/ISSUE_TEMPLATE/ticket.md: pass, equal to the template ticket.md with its holes filled", "1 passed by a template", "", "::error") end

fn test_check_issue_template_one_byte_changed_is_refused (): bool = let
  val dir = "build/pin-audit-tests/check-issue-changed"
  val () = _fresh(dir)
  val () = _plant(dir, "drift")
  val () = _issue_template(dir, "drift", "ticket.md", 100)
  val () = _changes(dir, ".github/ISSUE_TEMPLATE/ticket.md\n")
in _judge_run(dir, _check_options("drift", "planted/drift.git"), "GH_TOKEN=", 1,
     "::error title=pin audit::drift: .github/ISSUE_TEMPLATE/ticket.md: not canonical", "1 not canonical", "", "pass, equal") end

(* The arguments are exactly the three values: fewer or more are refused with status 2 *)
fn test_check_arguments_are_refused (): bool = let
  val dir = "build/pin-audit-tests/check-arguments"
  val () = _fresh(dir)
  val () = _changes(dir, "")
  val few = _judge_run(dir, args2(arg_text("--check"), arg_text("ok")), "GH_TOKEN=", 2, "usage: pin_audit", "--check <repository> <head directory> <changes file>", "", "::error")
  val many = _judge_run(dir, $L.list_vt_cons(arg_text("--check"), $L.list_vt_cons(arg_text("ok"), args3(arg_text("planted/ok.git"), arg_text("changes.txt"), arg_text("extra")))), "GH_TOKEN=", 2, "usage: pin_audit", "", "", "::error")
in few && many end

(* A list of changed files that cannot be read fails, named *)
fn test_check_missing_changes_file_fails (): bool = let
  val dir = "build/pin-audit-tests/check-no-list"
  val () = _fresh(dir)
in _judge_run(dir, $L.list_vt_cons(arg_text("--check"), $L.list_vt_cons(arg_text("ok"), args2(arg_text("planted/ok.git"), arg_text("absent.txt")))), "GH_TOKEN=", 1,
     "::error title=pin audit::the list of changed files could not be read", "", "", "pass") end

(* #937: a program found nowhere on PATH is not started (ENOENT): run_ok says no, run_into is
   Read_failed and run_keeping is ~1 with Read_failed, each with process's one message on standard output *)
fn test_a_program_found_nowhere_is_not_started (): bool = let
  var kept : $B.builder(0) = $B.create()
  var read : $B.builder(0) = $B.create()
  val ran = run_ok("pin-audit-test-no-such-program", no_arguments())
  val ended = run_into("pin-audit-test-no-such-program", no_arguments(), read)
  val @(status, kept_ended) = run_keeping("pin-audit-test-no-such-program", no_arguments(), kept)
  val @(read_array, _) = $B.to_arr(read)
  val () = $A.free<byte>(read_array)
  val @(kept_array, _) = $B.to_arr(kept)
  val () = $A.free<byte>(kept_array)
in ~ran && ~is_whole(ended) && status = ~1 && ~is_whole(kept_ended) end

(* #937: a program that exits is whole for run_ok and run_into, and run_keeping gives the status of a
   failing exit with what it wrote *)
fn test_a_program_that_exits_gives_its_status (): bool = let
  var read : $B.builder(0) = $B.create()
  var kept : $B.builder(0) = $B.create()
  val ran = run_ok("true", no_arguments())
  val ended = run_into("true", no_arguments(), read)
  val @(status, kept_ended) = run_keeping("false", no_arguments(), kept)
  val @(read_array, _) = $B.to_arr(read)
  val () = $A.free<byte>(read_array)
  val @(kept_array, _) = $B.to_arr(kept)
  val () = $A.free<byte>(kept_array)
in ran && is_whole(ended) && status = 1 && is_whole(kept_ended) end

(* #937: a failing exit keeps the standard output it wrote, with its status (run_status gives an
   exit as an answer, its standard error dropped) *)
fn test_a_failing_exit_keeps_its_standard_output (): bool = let
  var kept : $B.builder(0) = $B.create()
  val @(status, ended) = run_keeping("sh", args2(arg_text("-c"), arg_text("echo kept; echo lost >&2; exit 3")), kept)
  val @(kept_array, kept_length) = $B.to_arr(kept)
  val () = $A.free<byte>(kept_array)
in status = 3 && is_whole(ended) && kept_length = 5 end

(* #937: each helper that runs a program says why it did not run, with process's text. dist/debug/run_probe
   runs each helper on a program found nowhere on PATH and, for the directory forms, on a directory
   that is not there; its standard output is the label of each helper and the message the helper
   printed, which is read here whole, so a helper that drops its message fails this test *)
fn test_every_helper_says_why_it_did_not_run (): bool = let
  var said : $B.builder(0) = $B.create()
  val @(status, ended) = run_keeping("dist/debug/run_probe", no_arguments(), said)
  val @(said_array, length) = $B.to_arr(said)
  val @(frozen, view) = $A.freeze<byte>(said_array)
  val good = status = 0 && is_whole(ended)
  && output_has(view, length, "run_ok:\npin-audit-probe-no-such-program failed: could not be started, errno 2 (No such file or directory)\nit wrote nothing to standard error\nnext step: check that the program is installed, executable and on PATH\nrun_into:\n")
  && output_has(view, length, "run_into:\npin-audit-probe-no-such-program failed: could not be started, errno 2 (No such file or directory)\nit wrote nothing to standard error\nnext step: check that the program is installed, executable and on PATH\nrun_keeping:\n")
  && output_has(view, length, "run_keeping:\npin-audit-probe-no-such-program failed: could not be started, errno 2 (No such file or directory)\nit wrote nothing to standard error\nnext step: check that the program is installed, executable and on PATH\nrun_keeping_in:\n")
  && output_has(view, length, "run_keeping_in:\ntrue failed in pin-audit-probe-no-such-directory: the directory could not be entered, errno 2 (No such file or directory)\nit wrote nothing to standard error\nnext step: check that the directory exists, is a directory and may be entered\nrun_into_in:\n")
  && output_has(view, length, "run_into_in:\ntrue failed in pin-audit-probe-no-such-directory: the directory could not be entered, errno 2 (No such file or directory)\nit wrote nothing to standard error\nnext step: check that the directory exists, is a directory and may be entered\n"): bool
  val () = if good then () else print_range(view, 0, length)
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in good end

(* #937: every end of a read *)
fn test_every_end_of_a_read (): bool =
  is_whole(Read_whole())
  && ~is_whole(Read_too_long())
  && ~is_whole(Read_failed())

end
