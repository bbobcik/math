import Collatz
import Lean.Util.CollectAxioms

/- Check the public result against a forward definition independent of
the residue table. A return to a cycle is allowed at a later depth. -/
open Filter Topology Collatz.TreeStatement

private def step (x : ℤ) := if 2 ∣ x then x / 2 else (3*x+1) / 2

private def inputsAt (k : ℕ) (a : ℤ) : Set ℤ :=
  {x | step^[k] x = a ∧ ∀ i ≤ k, ¬ 3 ∣ step^[i] x}

private def countsAt (k : ℕ) : Set ℕ :=
  {(inputsAt k a).ncard | (a : ℤ) (_ : ¬ 3 ∣ a)}

-- An infinite set would have ncard zero. Exclude that interpretation.
example (k : ℕ) (a : ℤ) (ha : ¬ 3 ∣ a) : (inputsAt k a).Finite :=
  finite_level k ha

example :
    Tendsto (fun k : ℕ => ((sInf (countsAt k) : ℕ) : ℝ)^((k:ℝ)⁻¹)) atTop (𝓝 (4/3 : ℝ)) ∧
    Tendsto (fun k : ℕ => ((sSup (countsAt k) : ℕ) : ℝ)^((k:ℝ)⁻¹)) atTop (𝓝 (4/3 : ℝ)) :=
  limits

-- The choice of root may depend on depth, with no bound on its size.
example (a : ℕ → ℤ) (ha : ∀ k, ¬ 3 ∣ a k) :
    Tendsto (fun k : ℕ => ((inputsAt k (a k)).ncard : ℝ)^((k:ℝ)⁻¹)) atTop (𝓝 (4/3 : ℝ)) :=
  moving a ha

-- Reject every unapproved transitive assumption, including sorryAx.
run_cmd do
  for decl in [``finite_level, ``sizes_eq, ``limits, ``moving,
      ``Collatz.InverseTree.conjectureC_limits, ``Collatz.InverseTree.conjectureC] do
    let used ← Lean.collectAxioms decl
    Lean.logInfo m!"{decl} uses {used}"
    for ax in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
