import Profile.Radius

/-!
# Paying for a prescribed total at each cut

We need two estimates with the *same* admissible window. A grid test
is multiplied by the entire weight. The one-tick defect is applied
only after subtracting the affine terms, saving a factor a².

We first allow the polynomial (2+t)^80. At a late cut it can pay
both for the factor k+1 in the crude probability bound and for the
extra k needed to recover a². Then the common rate lemma absorbs the
whole polynomial. The resulting bounds can be summed in the cut t.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile.Given
open Real

/-- A common numerical constant for the early and late cases.
No useful threshold for numerical work is intended. -/
private def fee : ℝ := 530 + 2 * exp 64

/-- The non-polynomial part of the price depends only on the chosen rate. -/
def cost (c : ℝ) : ℝ := fee * exp ((80:ℝ)^2 / (2*(c/2)))

/-- Both factors are strictly positive. -/
theorem cost_pos (c : ℝ) : 0 < cost c := by unfold cost fee; positivity

variable {c : ℝ} {k m t : ℕ}

/-- The linear approximation is bounded even at a cut right at the
horizon. Here the coarse bound 1+k suffices. -/
private theorem affine_bound (w : Window c k m) (ht : t ≤ k) (i : ℕ) (hi : i ≤ t) :
    |1 + slope k m * center t i| ≤ (k:ℝ)+1 := by
  have hs : |slope k m| ≤ 1 := by linarith only [slope_bound k m,w.small]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_one,add_comm]
  exact add_le_add_left ((mul_le_of_le_one_left (abs_nonneg _) hs).trans
    ((center_bound t i hi).trans (Nat.cast_le.mpr ht))) _

/-- This is where the price of an unlikely prescribed total enters.
The early branch uses local variation of its conditional probabilities.
Only the late branch ever divides by a small number in an estimate. -/
private theorem rough (w : Window c k m) (ht : t ≤ k) (i : ℕ) (hi : i ≤ t) :
    let a := scale k m
    let P := fee * (2+(t:ℝ))^80 * rate (c/2) t
    |weight k m t i| * rate c t ≤ P ∧
    |error k m t i| * rate c t ≤ P * a^2 := by
  let z := 2+(t:ℝ)
  let r := rate (c/2) t
  have hr : 0 < r := rate_pos _ _
  have hr' : rate c t ≤ r := weaken (by linarith [w.positive]) _
  have hz : 1 ≤ z := by unfold z; linarith [Nat.cast_nonneg (α:=ℝ) t]
  have hw := (weight_bounds k m t i).1
  dsimp only
  rw [abs_of_nonneg hw]
  -- Use the affine estimate while its increment bound keeps the
  -- multiplier below two. Both parts then fit a quadratic in t.
  by_cases h : 32 * (t:ℝ) * scale k m ≤ 1
  · obtain ⟨hl,he⟩ := early w.horizon w.small ht h i hi
    have hu : weight k m t i ≤ 2 := by linarith only [(abs_le.mp hl).2,h]
    have hf : 528 ≤ fee := by unfold fee; linarith [exp_pos 64]
    have hp : (t:ℝ)^2 ≤ z^80 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (show (t:ℝ) ≤ z by unfold z; linarith) 2).trans
        (pow_le_pow_right₀ hz (by decide))
    constructor
    · refine (mul_le_mul hu hr' (rate_pos _ _).le (by norm_num)).trans ?_
      apply mul_le_mul_of_nonneg_right _ hr.le
      exact le_trans (by linarith only [hf] : 2 ≤ fee)
        (le_mul_of_one_le_right (by linarith only [hf]) (one_le_pow₀ hz))
    · refine (mul_le_mul he hr' (rate_pos _ _).le (by positivity)).trans ?_
      rw [mul_right_comm _ (scale k m ^ 2)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul hf hp (sq_nonneg _) (by linarith only [hf])) hr.le) (sq_nonneg _)
  · -- Beyond that cut the inverse binomial mass can be large.
    -- Its exponential part has already been paid in late_weight.
    -- The polynomial factor k+1 is now controlled in terms of t.
    have hl := w.late (lt_of_not_ge h)
    have hw' := w.late_weight (lt_of_not_ge h) i
    have hu : (k:ℝ)+1 ≤ 2*z^40 := by
      change (k:ℝ) ≤ z^40 at hl
      linarith [one_le_pow₀ (n:=40) hz]
    have hf : 2 * (exp 64 + 1) ≤ fee := by unfold fee; linarith
    have hf' : 0 < fee := by unfold fee; positivity
    have hb : ((k:ℝ)+1)*exp 64*r + ((k:ℝ)+1)*r ≤ fee*z^40*r := by
      rw [← add_mul,← mul_one ((k:ℝ)+1)] -- Combine the two prices.
      apply mul_le_mul_of_nonneg_right _ hr.le
      nlinarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ exp 64+1 by positivity),
        mul_le_mul_of_nonneg_right hf (show 0 ≤ z^40 by positivity)]
    constructor
    · refine hw'.trans (le_trans (le_add_of_nonneg_right
        (show 0 ≤ ((k:ℝ)+1)*r by positivity)) (hb.trans ?_))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (by decide)) hf'.le) hr.le
    · have he : |error k m t i| ≤ weight k m t i + ((k:ℝ)+1) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg hw]
        exact add_le_add_right (affine_bound w ht i hi) _
      have h₀ : |error k m t i| * rate c t ≤ fee*z^40*r := by
        refine (mul_le_mul_of_nonneg_right he (rate_pos _ _).le).trans ?_
        rw [add_mul]
        exact (add_le_add hw' (mul_le_mul_of_nonneg_left hr' (by positivity))).trans hb
      -- At a late cut, another copy of z^40 pays for 1/a² ≤ k.
      have hs : 1 ≤ z^40 * scale k m ^ 2 :=
        (scale_lower w.horizon m).trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
      refine h₀.trans ((le_mul_of_one_le_right (by positivity) hs).trans ?_)
      change _ ≤ fee * z^80 * r * scale k m ^ 2
      rw [show (80:ℕ)=40+40 by decide,pow_add]
      exact le_of_eq (by ring)

/-- The small exponent loss is paid once, uniformly for all admissible
counts. In particular these bounds can be applied to a full history
test after multiplication by the weight at its last recorded count. -/
theorem Window.paid (w : Window c k m) (ht : t ≤ k) (i : ℕ) (hi : i ≤ t) :
    |weight k m t i| * rate c t ≤ cost c * rate (c/4) t ∧
    |error k m t i| * rate c t ≤ cost c * rate (c/4) t * scale k m ^ 2 := by
  obtain ⟨hw,he⟩ := rough w ht i hi
  have hu := rate_weight (show 0 < c/2 by linarith [w.positive]) 80 t
  rw [show c/2/2=c/4 by ring] at hu
  rw [Nat.cast_ofNat] at hu
  have hb : fee * (2+(t:ℝ))^80 * rate (c/2) t ≤ cost c * rate (c/4) t := by
    rw [cost,mul_assoc fee,mul_assoc fee (exp _)]
    exact mul_le_mul_of_nonneg_left hu (by unfold fee; positivity)
  exact ⟨hw.trans hb,he.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))⟩

end Collatz.Profile.Given
