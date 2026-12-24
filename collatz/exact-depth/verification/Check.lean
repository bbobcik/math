import Collatz
import Lean.Util.CollectAxioms

-- Read the types and their transitive assumptions in the public import context.
open Collatz.InverseTree
#check exact_depth
#check DepthRates
#check grid_depth_rates
#check StationaryWords.Quarter.observedChi_eq
#check observed_total_rates
#check joint_counts
#check leaf_patterns
#check ternary_patterns
#check sharp_equivalences
#check extremes_iff_density
#check marked_exact
#check marked_weight
#check marked_layer_mean
#check joint_limit
#check marked_depth_mean
#check depth_limits
#check ae_depth_power
#check root_bounds
#check natural_roots_null
#check odd_count_power
#check odd_count_events
#check odd_count_in_probability
#check total_odd_error

-- Check the complete dependency graph of each result. A placeholder
-- anywhere in an imported proof would introduce an unapproved axiom.
run_cmd do
  for decl in [
      ``exact_depth, ``grid_depth_rates, ``observed_total_rates,
      ``StationaryWords.Quarter.observedChi_eq,
      ``joint_counts, ``leaf_patterns,
      ``ternary_patterns, ``sharp_equivalences, ``extremes_iff_density,
      ``marked_exact, ``marked_weight, ``marked_layer_mean,
      ``joint_limit, ``marked_depth_mean, ``depth_limits,
      ``ae_depth_power, ``root_bounds, ``natural_roots_null,
      ``odd_count_power, ``odd_count_events, ``odd_count_in_probability,
      ``total_odd_error] do
    let used ← Lean.collectAxioms decl
    Lean.logInfo m!"{decl} uses {used}"
    for ax in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
