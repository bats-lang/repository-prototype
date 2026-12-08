(* run_probe: runs each run helper of support.bats on a program found nowhere and, for the
   directory forms, on a directory that is not there, so a test reads, from this program's standard
   output, the one message process says for each (the helper's print of it); a label line comes
   before each. *)

#include "share/atspre_staload.hats"

#use builder as B
#use array as A

staload "support.sats"

fn _label (name: string): void = let
  val () = println! (name)
in fileref_flush(stdout_ref) end

fn _drop (out: $B.builder_v): void = let
  val @(array, _) = $B.to_arr(out)
in $A.free<byte>(array) end

implement main0 () = let
  var read : $B.builder(0) = $B.create()
  var kept : $B.builder(0) = $B.create()
  var kept_in : $B.builder(0) = $B.create()
  var directory : $B.builder(0) = $B.create()
  val () = $B.bput(directory, "pin-audit-probe-no-such-directory")
  var into_in : $B.builder(0) = $B.create()
  var into_directory : $B.builder(0) = $B.create()
  val () = $B.bput(into_directory, "pin-audit-probe-no-such-directory")
  val () = _label("run_ok:")
  val _ = run_ok("pin-audit-probe-no-such-program", no_arguments())
  val () = _label("run_into:")
  val _ = run_into("pin-audit-probe-no-such-program", no_arguments(), read)
  val () = _label("run_keeping:")
  val @(_, _) = run_keeping("pin-audit-probe-no-such-program", no_arguments(), kept)
  val () = _label("run_keeping_in:")
  val @(_, _) = run_keeping_in(directory, "true", no_arguments(), kept_in)
  val () = _label("run_into_in:")
  val _ = run_into_in(into_directory, "true", no_arguments(), into_in)
  val () = _drop(into_in)
  val () = _drop(read)
  val () = _drop(kept)
in _drop(kept_in) end
