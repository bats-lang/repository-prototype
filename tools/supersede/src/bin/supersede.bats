(* supersede REPOSITORY WORKFLOW HEAD_REF HEAD_SHA -- cancels the merge-queue runs of the
   workflow that the requested group supersedes (bats-lang/repository-prototype#522). The
   rule and the outputs are in src/supersede.bats. Its exit status is 1 when gh fails or
   answers what is no list of runs, 0 otherwise, 2 for arguments it does not take. *)

#include "share/atspre_staload.hats"

staload "supersede.sats"

implement main0 () = let
  val status = supersede_run()
in
  if status = 0 then () else exit_void(status)
end
