import TernaryChannel
import FPP.ExponentialSearch
import FPP.OccupiedLengths
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! The public entry points and their axiom dependencies. -/

#check FPP.unary_equivalences
#check FPP.tally_iff_exponential
#check FPP.length_equivalences
#check FPP.not_partition_separates
#check FPP.generation_to_tally

open TernaryChannel

#print TernaryChannel.Matches
#print TernaryChannel.achievable
#print TernaryChannel.minimumCost
#print TernaryChannel.result
#check TernaryChannel.simulation_minimum
#check TernaryChannel.exact_gap
#check TernaryChannel.perfect_iff
#check TernaryChannel.weights_correct

#print axioms TernaryChannel.simulation_minimum
#print axioms TernaryChannel.exact_gap
#print axioms TernaryChannel.perfect_iff
#print axioms TernaryChannel.ternary_correct
#print axioms TernaryChannel.result_correct
#print axioms TernaryChannel.weights_correct
#print axioms TernaryChannel.sensitivity


/- Check both local libraries, including helpers that do not occur in the
final proof terms. The standalone FPP audit also lists its 32 public names. -/
open Lean in
run_cmd do
  let env ← getEnv
  for (lib, expected) in #[ (`TernaryChannel, 8), (`FPP, 5) ] do
    let mut modules : Nat := 0
    let mut records : Nat := 0
    for name in env.header.moduleNames do
      if lib.isPrefixOf name then
        let some idx := env.getModuleIdx? name | throwError "Missing module {name}"
        modules := modules + 1
        for decl in env.header.moduleData[idx.toNat]!.constants do
          records := records + 1
          for ax in (← collectAxioms decl.name) do
            unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
              throwError "Unexpected axiom {ax} in {decl.name}"
    unless modules == expected do
      throwError "Expected {expected} {lib} modules, found {modules}"
    logInfo m!"Axiom audit passed for {lib} · {records} declaration records across {modules} local modules."

