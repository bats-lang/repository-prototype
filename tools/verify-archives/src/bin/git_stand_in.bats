(* git_stand_in -- the `git` of one verify-archives test (bats-lang/
   repository-prototype#1087; keyword: verify-archives tests).

   The test of a base whose archives cannot be listed copies this program
   as <case>/bin/git, first on the PATH verify_archives runs with. It fails
   the listing of the base worktree, `git -C <dir>/base ls-files ...`, with
   a line on standard error and status 128, as git's own failures exit; every
   other call is handed to the real git: this process is replaced (exec) by
   the first `git` of the PATH the test gives in VERIFY_TESTS_PATH (its own,
   without <case>/bin), with that PATH, so git and what it runs never come
   back here. *)

#include "share/atspre_staload.hats"

#use array as A
#use builder as B
#use env as E
#use list as L
#use process as P
#use result as R

staload "support.sats"

(* The arguments view[i, k), NUL-terminated strings back to back, as a list *)
fun _arguments {l:agz}{k:nat | k <= 65536}{i:nat | i <= k} .<k - i>.
  (view: !$A.borrow(byte, l, 65536), k: int k, i: int i): $L.listv($P.arg_entry) =
  if i >= k then $L.list_vt_nil()
  else let
    val stop = find_byte(view, k, i, 0)
  in
    if stop >= k then args1(arg_range("", view, i, stop, ""))
    else $L.list_vt_cons(arg_range("", view, i, stop, ""), _arguments(view, k, stop + 1))
  end

(* Whether the arguments view[0, k) are git, -C, a directory ending /base and ls-files *)
fn _base_listing {l:agz}{k:nat | k <= 65536} (view: !$A.borrow(byte, l, 65536), k: int k): bool = let
  val program_stop = find_byte(view, k, 0, 0)
in
  if program_stop >= k then false
  else let
    val option_stop = find_byte(view, k, program_stop + 1, 0)
  in
    if ~line_is(view, program_stop + 1, option_stop, "-C") then false
    else if option_stop >= k then false
    else let
      val directory_stop = find_byte(view, k, option_stop + 1, 0)
    in
      if directory_stop - (option_stop + 1) < 5 then false
      else if lit_step(view, directory_stop, directory_stop - 5, "/base") < 0 then false
      else if directory_stop >= k then false
      else line_is(view, directory_stop + 1, find_byte(view, k, directory_stop + 1, 0), "ls-files")
    end
  end
end

(* path[j, stop) and /git, as a builder *)
fn _git_in {l:agz}{j,stop:nat | j <= stop; stop <= 8192}
  (path: !$A.borrow(byte, l, 8192), j: int j, stop: int stop): [m:nat | m < 524288] $B.builder(m) = let
  var out : $B.builder(0) = $B.create()
  val () = put_range(path, j, stop, out)
  val () = $B.bput(out, "/git")
in out end

(* This process replaced by git of each entry of path[j, p) in turn, with the arguments view[0, k)
   and PATH path[0, p): the errno of the last exec, which returns only when it failed *)
fun _exec_git {lp,la:agz}{p:nat | p <= 8192}{j:nat | j <= p}{k:nat | k <= 65536} .<p - j>.
  (path: !$A.borrow(byte, lp, 8192), p: int p, j: int j, view: !$A.borrow(byte, la, 65536), k: int k): int = let
  val stop = find_byte(path, p, j, 58)
  val (nul | cells) = directory_cells(_git_in(path, j, stop))
  val @(frozen, program) = $A.barr_freeze(cells)
  val errno = $P.exec_inherit_env_with(nul | program, _arguments(view, k, 0), args1(arg_range("PATH=", path, 0, p, "")))
  val () = $A.cborrow_drop(frozen, program)
  val () = $A.barr_free($A.barr_thaw(frozen))
in
  if stop >= p then errno else _exec_git(path, p, stop + 1, view, k)
end

(* The real git run with the arguments view[0, k): only an errno when none could be *)
fn _real_git {l:agz}{k:nat | k <= 65536} (view: !$A.borrow(byte, l, 65536), k: int k): int = let
  var name : $B.builder(0) = $B.create()
  val () = $B.bput(name, "VERIFY_TESTS_PATH")
  val @(name_array, _) = $B.to_arr(name)
  val path = $A.alloc<byte>(8192)
  val p = $R.option_unwrap_or<[p:nat | p <= 8192] int p>($E.get_cstr(name_array, 524288, path, 8192), 0)
  val () = $A.free<byte>(name_array)
  val @(frozen, path_view) = $A.freeze<byte>(path)
  val errno = _exec_git(path_view, p, 0, view, k)
  val () = $A.drop<byte>(frozen, path_view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
  val () = prerrln! ("git_stand_in: no git could be run from VERIFY_TESTS_PATH (errno ", errno, ")")
in 127 end

implement main0 () = let
  val args = $A.alloc<byte>(65536)
  val k = $R.option_unwrap_or<[k:nat | k <= 65536] int k>($E.args_read(args, 65536), 0)
  val @(frozen, view) = $A.freeze<byte>(args)
  val status =
    (if _base_listing(view, k) then let
       val () = prerrln! ("fatal: git_stand_in: the base worktree's archives are not listed (a verify-archives test)")
     in 128 end
     else _real_git(view, k)): int
  val () = $A.drop<byte>(frozen, view)
  val () = $A.free<byte>($A.thaw<byte>(frozen))
in exit_void(status) end
