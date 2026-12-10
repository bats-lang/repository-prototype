(* supersede REPOSITORY WORKFLOW QUEUE_REF GROUP_SHA -- cancels the merge-queue runs of WORKFLOW
   that the requested group supersedes (bats-lang/repository-prototype#522; the rule is in
   src/supersede.bats). Its exit status is 0 when the runs were listed, 1 when they could not
   be or QUEUE_REF is not a queue ref, 2 for arguments it does not take. *)

#include "share/atspre_staload.hats"

staload "supersede.sats"

implement main0 () = let
  val status = supersede_run()
in
  if status = 0 then () else exit_void(status)
end
