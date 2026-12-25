import CPrime
import Ternary.SparseUniform
import Lean.Util.CollectAxioms

/-!
# What follows from the earlier proof alone?

This file deliberately imports neither Marked nor Profile. It uses
singletaps' version 2.0.0 (MIT, see collatz/marked/LICENSE-singletaps).
The goal is to distinguish the convergence of the old class averages
from the convergence of the individual levels studied in this paper.

There are two limits. First let the depth k increase with n+1 ternary
digits fixed. This gives W n. Then let n increase. All statements here
are on signed integer units. Uniform continuity with respect to ternary
congruences is the form needed to extend a function to the completion.
-/
set_option autoImplicit false
noncomputable section
namespace PriorChecks
open ApplegateLagarias MathFind.Raw MathFind.Bridge MathFind.Group
open Filter Finset Ternary.Critical Ternary.Critical.Sparse
open scoped Topology

/-- At fixed precision the depth limit averages over all the relevant
lifts of a residue. At k ≥ n there are 3^(k−n) of them. The left side
would describe a different problem if the sum were removed. -/
theorem first_limit (n : ℕ) (x : Target) :
    Tendsto (fun k : ℕ => (3/4:ℝ)^k *
      (∑ i ∈ range (3^(k-n)), (countStar k (x.val+i*3^(n+1)) : ℝ)) / (3:ℝ)^(k-n))
      atTop (𝓝 (W n x)) :=
  countStar_class_limit n x

/-- Combine the published estimates in the order used in C′. At the
last step use the upstream convergence theorem for W instead of ending
with the two constant bounds on numbers of leaves. -/
theorem class_profile :
    ∃ f : Target → ℝ, (∃ a b : ℝ, 0 < a ∧ ∀ x, a ≤ f x ∧ f x ≤ b) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x : Target, |W n x - f x| < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ d : ℕ, ∀ x y : Target,
        x.val ≡ y.val [ZMOD (3:ℤ)^d] → |f x - f y| < ε) := by
  -- The upstream proof already constructs a visible bound with a
  -- summable majorant. No quantitative bound from this paper is needed.
  obtain ⟨d,k,hd⟩ := settings_exist
  obtain ⟨H,σ,hσ,hv⟩ := signed_input hd
  obtain ⟨I⟩ := data_of_visible hd.pos hσ (coefficient_pos d) allowance_small hv
  -- The unmarked stopped series controls relative changes of W.
  -- Both the positive bounds and uniform convergence use that one series.
  have hs := relative_of_stopped hd.pos (stopped_of_analytic hd.pos (analytic I))
  obtain ⟨a,b,ha,hbounds⟩ := mean_bounds_of_summable hs
  obtain ⟨f,hf⟩ := exists_uniform_limit hs
  refine ⟨f,⟨a,b,ha,?_⟩,hf,hf.continuous⟩
  -- Keep the same two constants for every root. Only the passage to
  -- the limit in the closed interval [a,b] is pointwise here.
  intro x
  exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds (hf.pointwise x)
           (Eventually.of_forall fun n => (hbounds n x).1),
         le_of_tendsto_of_tendsto (hf.pointwise x) tendsto_const_nhds
           (Eventually.of_forall fun n => (hbounds n x).2)⟩

-- A dependency on the present paper or a new axiom would undermine
-- this comparison. The import list above and this check are independent
-- of the full audit in Check.lean.
#print axioms first_limit
#print axioms class_profile
run_cmd do
  for decl in [``first_limit, ``class_profile] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end PriorChecks
