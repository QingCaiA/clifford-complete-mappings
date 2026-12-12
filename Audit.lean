import CliffordCM
import Lean

open Lean

#print CliffordCM.HasCM
#print CliffordCM.Clifford
#print CliffordCM.Level
#print CliffordCM.Layer
#print CliffordCM.Table
#print CliffordCM.Bad
#print CliffordCM.Point
#print CliffordCM.Rise
#print CliffordCM.Cover
#print CliffordCM.Through
#print CliffordCM.Layout
#print CliffordCM.Sol
#print CliffordCM.Fork
#print CliffordCM.productTable
#print CliffordCM.boolGroup
#print CliffordCM.unitAt
#print CliffordCM.layerGroup
#print CliffordCM.intrinsicTable
#print CliffordCM.levelOrder
#print CliffordCM.forkOrder
#print CliffordCM.forkMeet
#print CliffordCM.line
#print CliffordCM.productSemigroup

#check CliffordCM.sufficient
#print axioms CliffordCM.sufficient
#check CliffordCM.finite_point
#print axioms CliffordCM.finite_point
#check CliffordCM.rise_le
#print axioms CliffordCM.rise_le
#check CliffordCM.rise_irr
#print axioms CliffordCM.rise_irr
#check CliffordCM.rise_trans
#print axioms CliffordCM.rise_trans
#check CliffordCM.through_between
#print axioms CliffordCM.through_between
#check CliffordCM.finite_levels
#print axioms CliffordCM.finite_levels
#check CliffordCM.three_levels
#print axioms CliffordCM.three_levels
#check CliffordCM.countable_rising_perm
#print axioms CliffordCM.countable_rising_perm
#check CliffordCM.countable_components
#print axioms CliffordCM.countable_components
#check CliffordCM.rising_perm
#print axioms CliffordCM.rising_perm
#check CliffordCM.rising_perm_iff_chains
#print axioms CliffordCM.rising_perm_iff_chains
#check CliffordCM.countable_cover_iff
#print axioms CliffordCM.countable_cover_iff
#check CliffordCM.criterion
#print axioms CliffordCM.criterion
#check CliffordCM.same_layers
#print axioms CliffordCM.same_layers
#check CliffordCM.countable_bad
#print axioms CliffordCM.countable_bad
#check CliffordCM.countable_finite
#print axioms CliffordCM.countable_finite
#check CliffordCM.zones
#print axioms CliffordCM.zones
#check CliffordCM.finitePlacement
#print axioms CliffordCM.finitePlacement
#check CliffordCM.productClifford
#print axioms CliffordCM.productClifford
#check CliffordCM.fork_through
#print axioms CliffordCM.fork_through
#check CliffordCM.fork_no_cover
#print axioms CliffordCM.fork_no_cover
#check CliffordCM.antichain_example
#print axioms CliffordCM.antichain_example
#check CliffordCM.infinite_matching
#print axioms CliffordCM.infinite_matching
#check CliffordCM.infinitePlacement
#print axioms CliffordCM.infinitePlacement
#check CliffordCM.unit_mul
#print axioms CliffordCM.unit_mul
#check CliffordCM.transport
#print axioms CliffordCM.transport
#check CliffordCM.clifford_iff
#print axioms CliffordCM.clifford_iff
#check CliffordCM.layout_of_cover
#print axioms CliffordCM.layout_of_cover
#check CliffordCM.necessary
#print axioms CliffordCM.necessary
#check CliffordCM.reserve
#print axioms CliffordCM.reserve
#check CliffordCM.place
#print axioms CliffordCM.place

run_cmd do
  let env ← getEnv
  let mut names : Std.HashSet Name := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`CliffordCM).isPrefixOf name then
      for n in data.constNames do names := names.insert n
  if names.size == 0 then throwError "No local declarations"
  let visit : CollectAxioms.M Unit := names.toArray.forM CollectAxioms.collect
  let (_, state) := (visit.run env).run {}
  for n in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do
      throwError "Unexpected axiom {n}"
  logInfo m!"PASS transitive axiom audit for {names.size} declarations, union {state.axioms}"
