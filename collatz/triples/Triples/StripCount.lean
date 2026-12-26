module

public import Triples.Area
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Many changes in a strip of short runs (Section 5)

The hypotheses of the counting lemma are stated directly on the two
lists of the same occurrences. Each row is a consecutive interval of
runs. Each lifetime is indexed by the ages of one linked run. The same
occurrences must be present in both orders. Their total area is at
least 2qm², with at most m rows and m columns.

The width fraction ρ is fixed independently of m. No effectivity is
claimed for the positive constant multiplying m^(1+β).
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples

/-- Choose ρ only after the required saving at the edge has been fixed. -/
private theorem edge_fraction {β a : ℝ} (hb : 0 < β) (hb1 : β < 1) (ha : 0 < a) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ n m T : ℕ, (n : ℝ) ≤ ρ*m → T ≤ m →
      8/(1-β) * (T * ((n : ℝ)^β / β)) ≤ a * mass β m := by
  let z := a * (1-β) * β / 8
  have pos := sub_pos.mpr hb1
  have zp : 0 < z := by unfold z; positivity
  refine ⟨z^β⁻¹, by positivity, ?_⟩
  intro n m T hn ht
  have lim := Real.rpow_le_rpow (Nat.cast_nonneg _) hn hb.le
  rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_inv_rpow zp.le hb.ne'] at lim
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast ht : (T : ℝ) ≤ m)
    (div_le_div_of_nonneg_right lim hb.le) (by positivity) (by positivity))
      (by positivity : 0 ≤ 8/(1-β))).trans
  unfold z mass
  exact le_of_eq (by field_simp)

/-- The finite counting lemma. The sum of widths and the number of
occurrences are computed from the actual row lists. In particular
the constants precede the trajectory and every geometric witness. -/
theorem strip_count {β q : ℝ} (hb : 0 < β) (hb1 : β < 1) (hq : 0 < q) :
    ∃ ρ c : ℝ, 0 < ρ ∧ 0 < c ∧
      ∀ (m n : ℕ) (x : ℕ → ℤ) (rows : List (List Run)) (as : List Lifetime),
      0 < m → (n : ℝ) ≤ ρ*m → rows.length ≤ m →
      Rows x n rows → rows.flatten.Perm (as.map Lifetime.runs).flatten →
      (∀ a ∈ as, 0 < a.n) → (∀ a ∈ as, a.n ≤ m) →
      (as.map residual).sum ≤ m → 2*q*m*m ≤ (width rows.flatten : ℝ) →
      c * mass β m ≤ (rows.flatten.length : ℝ) := by
  let k := min (q/4) (q^β*q)
  have kp : 0 < k := by unfold k; positivity
  have part : 0 < k/4 := by positivity
  obtain ⟨ρ, hr, edge⟩ := edge_fraction hb hb1 part
  obtain ⟨C, hc, upper⟩ := lifetime_bound hb hb1 part
  refine ⟨ρ, k/2/C, hr, by positivity, ?_⟩
  intro m n x rows as mp hn ht valid eq live duration fit area
  have same : width rows.flatten = width (as.map Lifetime.runs).flatten :=
    (eq.map Run.width).sum_eq
  rw [same] at area
  have lower := area_lower hb hb1 hq mp as live duration fit area
  have bound := upper x n m rows as valid eq live fit
  have loss := edge n m rows.length hn ht
  rw [div_mul_eq_mul_div, div_le_iff₀ hc]
  unfold k at *
  linarith only [lower, bound, loss]

end Collatz.Triples
