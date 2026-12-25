import Profile.Central

/-!
# An affine approximation to a short prefix weight

For k trials with prescribed total m write d=m−k/4, a=(√k+|d|)/k.
Up to a cut t with 32 t a ≤ 1, each ratio g changes by at most
32 a per step, so it remains at most two. Subtracting the linear
increment at each step costs O(t a²), and summing gives O(t² a²).

This proves the needed uniform falling-factorial estimate without
taking logarithms or dividing by a prefix probability. The argument
also identifies the sign of the correction independently of the
absolute local approximation.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile.Given
open Real

/-- The window we will use keeps the scale at most 1/8.
Both zero and the far endpoint k then lie outside the window. -/
theorem feasible {k m : ℕ} (hk : 0 < k) (hs : scale k m ≤ 1/8) : m ≤ k := by
  have he := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) k)
  rw [scale_mul hk,center] at he
  exact_mod_cast (show (m:ℝ) ≤ k by
    linarith [sqrt_nonneg (k:ℝ),le_abs_self ((m:ℝ)-k/4),Nat.cast_nonneg (α:=ℝ) k])

/-- An error of one trial at the root is already covered by the scale. -/
theorem scale_one {k : ℕ} (hk : 0 < k) (m : ℕ) : 1 ≤ (k:ℝ) * scale k m := by
  rw [scale_mul hk]
  exact le_add_of_le_of_nonneg (one_le_sqrt.mpr (by exact_mod_cast hk)) (abs_nonneg _)

/-- The discrepancy d/k multiplied by the natural inverse variance. -/
def slope (k m : ℕ) : ℝ := (center k m / k) / variance

/-- Bound the slope at the original horizon. -/
theorem slope_bound (k m : ℕ) : |slope k m| ≤ 6 * scale k m := by
  simp only [slope,scale,variance,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k),
    abs_of_pos (by norm_num : (0:ℝ) < 3/16)]
  have he := div_le_div_of_nonneg_right
    (le_add_of_nonneg_left (sqrt_nonneg (k:ℝ)) (a:=|center k m|)) (Nat.cast_nonneg (α:=ℝ) k)
  linarith only [he,div_nonneg (abs_nonneg (center k m)) (Nat.cast_nonneg (α:=ℝ) k)]

/-- Before multiplying by the current likelihood ratio, the remaining
bias differs from the original one by at most 4t/k. The denominator
k−t stays at least half the horizon, by the early-cut condition. -/
private theorem remaining {k t i m : ℕ} (hk : 0 < k) (hs : scale k m ≤ 1/8)
    (ht : 32 * (t:ℝ) * scale k m ≤ 1) (hi : i ≤ t) :
    let a := scale k m
    let L := (center k m - center t i) / ((k:ℝ)-t)
    |L| ≤ 4*a ∧ |L - center k m / k| ≤ 4*t*a^2 := by
  let a := scale k m
  have ha : 0 < a := by unfold a scale; positivity
  have hk' : (0:ℝ) < k := by positivity
  -- The early-cut condition gives an absolute bound on t·a.
  -- Since k·a is at least one, at least half the horizon remains.
  have ht' : 2*(t:ℝ) ≤ k := by
    apply le_of_mul_le_mul_right _ ha
    unfold a
    linarith only [ht,scale_one hk m]
  have hu : 0 < (k:ℝ)-t := by linarith
  -- The other scale inequality is k·a² ≥ 1. This covers the
  -- displacement by t even at the exact center of the window.
  have hv : (t:ℝ) ≤ k*a := by
    apply le_of_mul_le_mul_right _ ha
    unfold a
    nlinarith only [ht,scale_lower hk m]
  have hd : |center k m| ≤ (k:ℝ)*a := by
    rw [show (k:ℝ)*a = _ from scale_mul hk m]
    exact le_add_of_nonneg_left (sqrt_nonneg _)
  have hc := center_bound t i hi
  constructor
  · rw [abs_div,abs_of_pos hu,div_le_iff₀ hu]
    refine (abs_sub _ _).trans ?_
    change _ ≤ 4*a*_
    nlinarith only [hd,hc,hv,mul_le_mul_of_nonneg_right ht' ha.le]
  · have hb : |center k m / k| ≤ 1 := by
      rw [abs_div,abs_of_pos hk',div_le_one hk']
      exact center_bound k m (feasible hk hs)
    -- Clear k−t first. The large linear terms in d then cancel,
    -- leaving t times the original bias and the prefix deviation.
    apply le_of_mul_le_mul_left _ hu
    rw [← abs_of_pos hu,← abs_mul,abs_of_pos hu,mul_sub,mul_div_cancel₀ _ hu.ne',
      show center k m - center t i - ((k:ℝ)-t)*(center k m/k) =
        (t:ℝ)*(center k m/k) - center t i by field_simp; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg t)]
    have he := mul_le_mul_of_nonneg_right ht' (sq_nonneg (scale k m))
    have hh := scale_lower hk m
    have hg : 1 ≤ 2 * ((k:ℝ)-t) * scale k m ^ 2 := by linarith only [he,hh]
    linarith only [hc,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) t),
      mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) t)]

/-- Subtract the constant and linear terms from the prefix weight. -/
def error (k m t i : ℕ) : ℝ :=
  weight k m t i - (1 + slope k m * center t i)

/-- The two estimates must be advanced together. The first keeps g
bounded by two, the second is the error after retaining the linear term. -/
theorem early {k m t : ℕ} (hk : 0 < k) (hs : scale k m ≤ 1/8) (ht : t ≤ k)
    (h : 32 * (t:ℝ) * scale k m ≤ 1) (j : ℕ) (hj : j ≤ t) :
    |weight k m t j - 1| ≤ 32 * t * scale k m ∧
    |error k m t j| ≤ 528 * (t:ℝ)^2 * scale k m ^ 2 := by
  induction t generalizing j with
  | zero =>
    have he : j = 0 := by omega
    simp [he,error,start (feasible hk hs),center]
  | succ t ih =>
    let a := scale k m
    have ha : 0 < a := by unfold a scale; positivity
    rw [Nat.cast_succ] at h
    have h₀ : 32 * (t:ℝ) * a ≤ 1 := by change 32 * _ * a ≤ 1 at h; linarith
    -- Each child count can be realized from a parent by a zero
    -- or a one. The multiplier r records which of the two was used.
    obtain ⟨i,hi,r,hr,hw,hd⟩ := transition (show t < k by omega) m hj
    obtain ⟨h₁,h₂⟩ := ih (by omega) h₀ i hi
    let L := (center k m - center t i) / ((k:ℝ)-t)
    obtain ⟨hl,he⟩ := remaining hk hs h₀ hi
    change |L| ≤ 4*a at hl
    have hw' : |weight k m t i| ≤ 2 := by
      rw [abs_of_nonneg (weight_bounds _ _ _ _).1]
      unfold a at h₀
      linarith only [(abs_le.mp h₁).2,h₀]
    constructor
    · -- The parent is within one of unity. Multiplying its bound
      -- of two by the two factors of four gives 32 per unit of a.
      have hstep : |weight k m (t+1) j - weight k m t i| ≤ 4 * (2 * (4*a)) := by
        rw [hw,abs_mul,abs_mul]
        exact mul_le_mul hr (mul_le_mul hw' hl (abs_nonneg _) (by norm_num))
          (by positivity) (by norm_num)
      rw [Nat.cast_succ]
      refine (abs_sub_le _ (weight k m t i) _).trans ?_
      unfold a at hstep
      linarith only [hstep,h₁]
    · -- Subtracting the linear term leaves a product of two
      -- small deviations plus the change in the remaining bias.
      -- The constant 528 comes from 4·(32·4+4).
      have heq : error k m (t+1) j - error k m t i =
          r * ((weight k m t i - 1) * L + (L - center k m / k)) := by
        unfold error
        rw [show weight k m (t+1) j = weight k m t i + r * (weight k m t i * L)
          by linarith only [hw],show center (t+1) j = center t i + r * variance by linarith only [hd]]
        unfold slope variance
        ring
      have hstep : |error k m (t+1) j - error k m t i| ≤ 528 * t * a^2 := by
        rw [heq,abs_mul]
        refine (mul_le_mul hr (abs_add_le _ _) (abs_nonneg _) (by norm_num)).trans ?_
        rw [abs_mul]
        have hu := mul_le_mul h₁ hl (abs_nonneg _) (by positivity)
        change |L - center k m / k| ≤ 4*t*a^2 at he
        change |weight k m t i - 1| ≤ 32*t*a at h₁
        change _ ≤ 32*t*a*(4*a) at hu
        linarith only [hu,he]
      rw [Nat.cast_succ]
      have hv := abs_add_le (error k m (t+1) j - error k m t i) (error k m t i)
      rw [sub_add_cancel] at hv
      unfold a at hstep
      nlinarith only [hv,hstep,h₂,sq_nonneg (scale k m),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (sq_nonneg (scale k m))]

end Collatz.Profile.Given
