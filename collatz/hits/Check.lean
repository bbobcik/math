import Hits
import Lean.Util.CollectAxioms

open Collatz.Hits
#print Collatz.Hits.Path
#print Fall
#print Realizes
#print target
#print deadline
#check attainment
#check length_cutoff
#check width_cutoff
#check sharp
#print axioms attainment
#print axioms length_cutoff
#print axioms width_cutoff
#print axioms records
#print axioms sharp
#check zero_iff
#print axioms zero_iff
#check short_budget
#print axioms short_budget
#check inverse_units
#print axioms inverse_units
#check translated
#print axioms translated
#check squeeze
#print axioms squeeze
#check weight_test
#print axioms weight_test
#check deadline_of_estimates
#print axioms deadline_of_estimates

-- Both figures charge inputs, even when individual triples overlap.
example : count (fun i => [15,23,35,53][i]?.getD 0) 4 3 = 2 ∧
    count (fun i => [455,683,1025,769,577][i]?.getD 0) 8 4 = 1 := by decide +kernel

-- Check the quantifier order with the clock and hit target expanded.
example (n K : ℕ) (hn : 500 ≤ n) (hk : 49 ≤ K) :
    ∀ M : ℕ, ∃ x s, Fall x (n+deadline n) ∧ Collatz.Triples.Diagram x s (n+deadline n) ∧
      s 0 = 0 ∧ s n = ⌊(Real.log 3 / Real.log 2)*n⌋₊ ∧ M < x 0 ∧ x 0 % 12 = 3 ∧
      count x K n = ⌊(2-Real.log 3 / Real.log 2)*n⌋₊ :=
  fun M => sharp n K M hn (by omega)
#check Collatz.Hits.sign
#print axioms Collatz.Hits.sign
#check long_squeeze
#print axioms long_squeeze
#check deadline_from_table
#print axioms deadline_from_table

#print Collatz.Hits.Local
#print Collatz.Hits.Estimates
#check terminal_of_clean
#print axioms terminal_of_clean
#check future_of_clean
#print axioms future_of_clean
#check matched
#print axioms matched
#check long_of_local
#print axioms long_of_local
#check long_path
#print axioms long_path
#check long_minimum
#print axioms long_minimum
#check recovery_bound
#print axioms recovery_bound
#print Collatz.Hits.ShortChecks
#check visit7
#check visit17
#check estimates
#print axioms estimates
#check Collatz.Hits.Joint.checked
#print axioms Collatz.Hits.Joint.checked
#check deadline_table
#print axioms deadline_table
#check descent
#print axioms descent
#check minimum
#print axioms minimum
-- Follow the Paper IV verification convention. Check generated and
-- private declarations as well as the named theorems, recursively.
run_cmd do
  let header := (← Lean.getEnv).header
  let mut checked : Nat := 0
  let mut modules : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if (`Hits).isPrefixOf mod then
      modules := modules + 1
      for decl in data.constNames do
        for ax in ← Lean.collectAxioms decl do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "unexpected axiom {ax} in {decl}"
        checked := checked + 1
  unless checked > 0 do throwError "no declarations from Hits"
  Lean.logInfo m!"Checked {checked} declarations from {modules} local modules"
