import Collatz
import Lean.Util.CollectAxioms

open StationaryWords StationaryWords.Critical

-- Check the implication used for a limit of cyclic samples against
-- the aggregate library. No assumption of extremality is supplied.
example {x : Law} {a : ℝ} (hx : x ∈ domain) (cost : mean x ≤ a)
    (large : (a - 1) * Real.log (3/2) ≤ rate residual x) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ a = 1 + 2*l ∧
      ∀ u, x u = l * critical.law u + (1-l) * spine u := by
  rw [show Real.log (3/2) = critical.t from price.symm] at large
  obtain ⟨eq,l,h0,h1,mix⟩ := Critical.identify hx cost large
  exact ⟨l,h0,h1,eq.symm.trans (mixture_mean hx mix),mix⟩

#check Critical.tick_segment
#check Critical.adjacent

-- Reject unexpected transitive assumptions, including any proof placeholder.
run_cmd do
  for decl in [``Critical.identify, ``Critical.mixture_mean, ``Critical.tick_segment,
      ``Critical.adjacent] do
    let used ← Lean.collectAxioms decl
    Lean.logInfo m!"{decl} uses {used}"
    for ax in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
