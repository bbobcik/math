module

public import Collatz.EntropyCompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Disjoint windows and their offsets

Disjoint windows of a fixed width. An index records both a window
position and a possible conditioning history. Its weight is the probability
of that history divided by the long time horizon. The total need not be one.
The sum over histories may be infinite even for a fixed horizon.
-/

@[expose] public section
noncomputable section
namespace FiniteEntropy
open Real Filter Topology

/-- At each history, charge the two information costs together. This equals
the entropy gain plus twice the input information, even for dependent laws. -/
def charge {G : Type*} [Fintype G] [AddCommGroup G] (p : G → G → ℝ) :=
  H (row (shear p)) - H (row p) + 2 * info p

/-- Separate dependence before addition from dependence after the shear. -/
theorem charge_eq {G : Type*} [Fintype G] [AddCommGroup G] (p : G → G → ℝ) :
    charge p = info p + info (shear p) := by
  unfold charge
  rw [gain]
  ring

/-- Pass a local gain to a sum. The credited weights v are zero outside
the chosen histories. Summability of the total cost suffices. -/
theorem sum_credit {I : Type*} {w v f : I → ℝ} {ξ : ℝ} (hx : 0 < ξ)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, v i ≤ w i) (hf : ∀ i, 0 ≤ f i)
    (good : ∀ i, 0 < v i → ξ ≤ f i) (hs : Summable fun i => w i * f i) :
    ξ * (∑' i, v i) ≤ ∑' i, w i * f i := by
  have bound (i : I) : ξ * v i ≤ w i * f i := by
    rw [mul_comm ξ]
    rcases (hv i).eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact mul_nonneg ((hv i).trans (hw i)) (hf i)
    · exact mul_le_mul (hw i) (good i h) hx.le ((hv i).trans (hw i))
  have small := hs.of_nonneg_of_le (fun i => mul_nonneg hx.le (hv i)) bound
  rw [← tsum_mul_left]
  exact small.tsum_le_tsum bound hs

/-- A fixed positive mass of active windows with entropy deficit is
incompatible with vanishing average charge. The order of quantifiers
keeps the width fixed as the horizon grows. -/
theorem no_overlap {K : ℕ} [NeZero K] (tag : ZMod (3 ^ K) →+* ZMod 3)
    {A B ρ : ℝ} (ha : A < log (Fintype.card (ZMod (3 ^ K)))) (hb : 0 < B) (hr : 0 < ρ)
    {I : Type*} (p : ℕ → I → ZMod (3 ^ K) → ZMod (3 ^ K) → ℝ)
    (w v : ℕ → I → ℝ) (laws : ∀ n i, Law (p n i))
    (hv : ∀ n i, 0 ≤ v n i) (hw : ∀ n i, v n i ≤ w n i)
    (event : ∀ n i, 0 < v n i →
      H (row (p n i)) ≤ A ∧ B ≤ H (observe tag (col (p n i))))
    (hs : ∀ n, Summable fun i => w n i * charge (p n i))
    (mass : ∀ᶠ n in atTop, ρ ≤ ∑' i, v n i)
    (low : Tendsto (fun n => ∑' i, w n i * charge (p n i)) atTop (𝓝 0)) : False := by
  obtain ⟨ξ, hx, g⟩ := trit_gain tag ha hb
  apply (mul_pos hx hr).not_ge
  apply ge_of_tendsto low
  filter_upwards [mass] with n hn
  apply (mul_le_mul_of_nonneg_left hn hx.le).trans
  apply sum_credit hx (hv n) (hw n) _ _ (hs n)
  · intro i
    rw [charge_eq]
    exact add_nonneg (info_nonneg (laws n i)) (info_nonneg (laws n i).shearLaw)
  · intro i hi
    obtain ⟨a, b⟩ := event n i hi
    exact sub_le_iff_le_add.mp (g _ (laws n i) a b)

end FiniteEntropy
