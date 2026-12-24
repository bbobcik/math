import Collatz
import Lean.Util.CollectAxioms

/-!
# Statement checks for the critical-weight supplement

Import the same public library as a reader. The examples below check the
encoding of a gap list and the implication needed at (4.3). The last
block audits the dependencies of each declaration listed in §7.
A successful run verifies these interfaces, leaving the passage from
finite paths to a stationary law to the paper.
-/

open StationaryWords StationaryWords.Critical

-- The gap lists (1,2) and (2,1) give residues 2 and 4 modulo 9.
-- Indices count doublings. Reversing the list would swap these tests.
-- For both lists the total cost is three. Modulo nine the second term
-- 3/8 is six. The first term is 1/2 or 1/4, giving five or seven.
-- Reduce their sums modulo nine to obtain two and four respectively.
example : digits 2 (0, 1, ()) = 2 := by decide +kernel
example : digits 2 (1, 0, ()) = 4 := by decide +kernel

-- Check the implication used for a limit of cyclic samples against
-- the aggregate library. No assumption of extremality is supplied.
example {x : Law} {a : ℝ} (hx : x ∈ domain) (cost : mean x ≤ a)
    (large : (a - 1) * Real.log (3/2) ≤ rate residual x) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ a = 1 + 2*l ∧
      ∀ u, x u = l * critical.law u + (1-l) * spine u := by
  -- Express the premise using the literal critical weight so that a
  -- change to the library parameter cannot silently change this test.
  rw [show Real.log (3/2) = critical.t from price.symm] at large
  obtain ⟨eq,l,h0,h1,mix⟩ := Critical.identify hx cost large
  -- The existential quantifier precedes the universal one. A separate
  -- coefficient for each cylinder would fail this statement.
  exact ⟨l,h0,h1,eq.symm.trans (mixture_mean hx mix),mix⟩

-- The first three types distinguish the subcritical numerator estimate
-- from its normalization under a lower bound. The last two show what
-- the critical proof exports after the conversion from gaps to ticks.
#check Tilt.rigidity
#check Collatz.InverseTree.rare_intervals
#check Collatz.InverseTree.weighted_patterns_of_lower
#check Critical.tick_segment
#check Critical.adjacent

-- Reject unexpected transitive assumptions, including any proof placeholder.
-- collectAxioms follows imported proofs as well as local ones. The list
-- permits propositional extensionality, classical choice and quotient
-- soundness. A declaration using sorryAx would fail this check.
run_cmd do
  for decl in [``Critical.extreme_bound, ``Critical.test, ``Critical.rigidity,
      ``Critical.identify, ``Critical.mixture_mean, ``Critical.tick_segment,
      ``Critical.adjacent] do
    let used ← Lean.collectAxioms decl
    Lean.logInfo m!"{decl} uses {used}"
    for ax in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
