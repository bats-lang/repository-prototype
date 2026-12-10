(* recheck_list REPOSITORY -- writes pulls=<the open pull requests of REPOSITORY as a JSON list>
   for canonical-files-recheck's matrix (bats-lang/repository-prototype#1058; the rule is in
   src/recheck_list.bats). Its exit status is 0 when they were listed, 1 when the list is
   refused, 2 for arguments it does not take. *)

#include "share/atspre_staload.hats"

staload "recheck_list.sats"

implement main0 () = let
  val status = recheck_list_run()
in
  if status = 0 then () else exit_void(status)
end
