(* verify_archives BASE -- checks the archives a change adds to this repository against the commit
   BASE the change is made on, run in the repository's checkout with bats on PATH
   (bats-lang/repository-prototype#1056; the checks are in src/verify.bats). Its exit status is 0
   when the change passed, 1 when it was refused, 2 for arguments it does not take. *)

#include "share/atspre_staload.hats"

staload "verify.sats"

implement main0 () = let
  val status = verify_run()
in
  if status = 0 then () else exit_void(status)
end
