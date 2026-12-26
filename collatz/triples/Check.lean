import Triples
import Lean.Util.CollectAxioms

/-!
# Independent checks of the exported declarations

Use the library entry point only. Restate the arithmetic bound with
arbitrary signed inputs, arbitrary offsets, and divisibility of the full
sum. In particular there is no hypothesis on a proper subsum.
-/

set_option autoImplicit false
open Collatz.Triples

/-- State the age comparison directly in terms of coefficient and
magnitude budgets. The loss is fixed before the dimension bound and
the age threshold is uniform in the actual number of terms. -/
theorem check_age (ε : ℝ) (pos : 0 < ε) (D : ℕ) :
    ∃ H : ℕ, ∀ n ≤ D, ∀ h L X : ℕ, H ≤ h →
      ∀ a : Fin (n+1) → ℤ, ∀ v : Fin (n+1) → ℕ,
      (∀ i, a i ≠ 0) →
      (∑ i, a i * 2 ^ v i) ≠ 0 →
      (3 : ℤ)^h ∣ ∑ i, a i * 2 ^ v i →
      (∏ i, |(a i : ℝ)|) ≤ (2 : ℝ)^X →
      (∀ i, |(a i : ℝ)| * 2 ^ v i ≤ (2 : ℝ)^L) →
      (h : ℝ) ≤ X + ε * L := by
  obtain ⟨H, useH⟩ := uniform_age_estimate pos D
  refine ⟨H, ?_⟩
  intro n hn h L X hh a v nz hs hd hc hm
  refine useH n hn h L X hh a v (fun i => mul_ne_zero (nz i) (by positivity)) hs hd hc ?_
  intro i
  push_cast
  rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact hm i

-- A four-bit run scores twice. The endpoint would add a hit if the
-- first row alone were followed by a charged second row.
example : copies 15 4 = 2 ∧ copies 15 3 = 1 ∧ copies 15 2 = 0 := by decide
example : cost examplePath 4 1 = 2 ∧ cost examplePath 4 2 = 3 := by decide

#check Collatz.Triples.minimum_mono
#check Collatz.Triples.old_run_gap
#check Collatz.Triples.selected_age
#check Collatz.Triples.row_age
#check Collatz.Triples.strip_count
#check Collatz.Triples.trajectory_count
#check Collatz.Triples.leading_count
#check Collatz.Triples.interior_count
#check Collatz.Triples.window_count
#check Collatz.Triples.growing_lower
#check Collatz.Triples.wide_terminal
#check Collatz.Triples.table_lift
#check Collatz.Triples.switch_lift
#check Collatz.Triples.narrow_of_tests
#check Collatz.Triples.exponent_of_table
#print axioms Collatz.Triples.table_lift
#print axioms Collatz.Triples.switch_lift
#print axioms Collatz.Triples.exponent_of_table
#print axioms Collatz.Triples.wide_terminal
#print axioms Collatz.Triples.growing_lower
#check Collatz.Triples.block_compression
#check Collatz.Triples.Segment.diagram
#check Collatz.Triples.Diagram.track
#print axioms Collatz.Triples.Diagram.track
#print axioms Collatz.Triples.window_count
#print axioms Collatz.Triples.interior_count
#print axioms Collatz.Triples.leading_count
#print axioms Collatz.Triples.trajectory_count
#print axioms Collatz.Triples.strip_count
#print axioms Collatz.Triples.row_age
#print axioms Collatz.Triples.selected_age
#print axioms Collatz.Triples.old_run_gap
#print axioms check_age

#check Collatz.Triples.narrow_limit
#print axioms Collatz.Triples.narrow_limit
#print axioms Collatz.Triples.locked

#check Collatz.Triples.wide_exact
#print Collatz.Triples.EventualTable
#check Collatz.Triples.wide_limit
#check Collatz.Triples.threshold_exponent
#check Collatz.Triples.endpoint_counterexample
#print axioms Collatz.Triples.wide_exact
#print axioms Collatz.Triples.wide_limit
#print axioms Collatz.Triples.threshold_exponent
#print axioms Collatz.Triples.endpoint_counterexample

#check Collatz.Triples.endpoint_lower
#print axioms Collatz.Triples.endpoint_lower

-- Follow the Paper IV verification convention. Check generated and
-- private declarations as well as the named theorems, recursively.
run_cmd do
  let header := (← Lean.getEnv).header
  let mut checked : Nat := 0
  let mut modules : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if (`Triples).isPrefixOf mod then
      modules := modules + 1
      for decl in data.constNames do
        for ax in ← Lean.collectAxioms decl do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "unexpected axiom {ax} in {decl}"
        checked := checked + 1
  unless checked > 0 do throwError "no declarations from Triples"
  Lean.logInfo m!"Checked {checked} declarations from {modules} local modules"
