module

public import Collatz.SignalDecay
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A uniform finite tail bound for sequences dominated eventually by a
summable power. The proof compares each term with the drop of the power
`x^(1-a)` and telescopes over a finite interval. -/

@[expose] public section
noncomputable section
namespace TritPrice
open Filter Real Finset

/-- The power drop over one step dominates a fixed positive multiple of
`i^(-a)`. The truncated exponent keeps Bernoulli's inequality in [0,1]. -/
private theorem power_step (a : ℝ) (ha : 1 < a) (i : ℕ) (hi : 1 ≤ i) :
    (min 1 (a-1) / 2) * (i:ℝ)^(-a) ≤
      (i:ℝ)^(1-a) - ((i+1:ℕ):ℝ)^(1-a) := by
  let x : ℝ := i
  let y : ℝ := i+1
  let β : ℝ := min 1 (a-1)
  have xp : 0 < x := by dsimp [x]; exact_mod_cast (by omega : 0 < i)
  have yp : 0 < y := by dsimp [y]; positivity
  have xy : y = x+1 := by simp [x,y]
  have xone : 1 ≤ x := by dsimp [x]; exact_mod_cast hi
  have bp : 0 < β := lt_min (by norm_num) (by linarith)
  have b1 : β ≤ 1 := min_le_left _ _
  have ba : β ≤ a-1 := min_le_right _ _
  have rpos : 0 < x/y := div_pos xp yp
  have rle : x/y ≤ 1 := (div_le_one yp).2 (by linarith)
  have expcomp : (x/y)^(a-1) ≤ (x/y)^β :=
    Real.rpow_le_rpow_of_exponent_ge rpos rle ba
  have bern := rpow_one_add_le_one_add_mul_self (s := -1/y)
    (by
      have h : (1:ℝ)/y ≤ 1 := (div_le_one yp).2 (by linarith)
      rw [neg_div]
      linarith)
    (le_of_lt bp) b1
  have ratio : (x/y)^β ≤ 1 - β/y := by
    have e : 1 + -1/y = x/y := by rw [xy]; field_simp; ring
    rw [e] at bern
    convert bern using 1; ring
  have xr : x^(1-a) = x * x^(-a) := by
    rw [show 1-a = 1 + -a by ring, Real.rpow_add xp, Real.rpow_one]
  have yr : y^(1-a) = x^(1-a) * (x/y)^(a-1) := by
    rw [Real.div_rpow xp.le yp.le, Real.rpow_sub xp, Real.rpow_sub yp]
    rw [Real.rpow_one, Real.rpow_one]
    have px : x^(a-1) > 0 := Real.rpow_pos_of_pos xp _
    have py : y^(a-1) > 0 := Real.rpow_pos_of_pos yp _
    have xa : x^a = x * x^(a-1) := by
      have h := Real.rpow_add xp (1:ℝ) (a-1)
      simp only [Real.rpow_one] at h
      convert h using 1; congr 1; ring
    have ya : y^a = y * y^(a-1) := by
      have h := Real.rpow_add yp (1:ℝ) (a-1)
      simp only [Real.rpow_one] at h
      convert h using 1; congr 1; ring
    rw [xa,ya]
    field_simp
  have pw : 0 ≤ x^(-a) := Real.rpow_nonneg xp.le _
  have f : β / 2 ≤ x * (β/y) := by
    have : 0 ≤ β * (x-1) := mul_nonneg bp.le (by linarith)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ yp).2
    rw [xy]
    nlinarith
  have f' := mul_le_mul_of_nonneg_right f pw
  have r : β/y ≤ 1 - (x/y)^(a-1) := by linarith
  have rr := mul_le_mul_of_nonneg_left r (Real.rpow_nonneg xp.le (1-a))
  push_cast
  change β/2*x^(-a) ≤ x^(1-a) - y^(1-a)
  rw [xr] at rr
  rw [yr,xr]
  nlinarith

/-- A finite interval of a discrete power derivative telescopes. -/
private theorem power_telescope (a : ℝ) (l n : ℕ) (h : l ≤ n) :
    (∑ i ∈ Ico l n, ((i:ℝ)^(1-a) - ((i+1:ℕ):ℝ)^(1-a))) =
      (l:ℝ)^(1-a) - (n:ℝ)^(1-a) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn, ih]
    ring

/-- An eventually dominated nonnegative sequence has a uniform finite tail
of order `l^(1-a)`, for every upper endpoint including `n < l`. The
upper bound applies to signed sequences as well. -/
theorem power_tail {d : ℕ → ℝ} {a : ℝ} (ha : 1 < a)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in atTop, d i ≤ C * ((i:ℝ)^(-a) : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ l : ℕ in atTop, ∀ n : ℕ,
      (∑ i ∈ Finset.Ico l n, d i) ≤ C * ((l:ℝ)^(1-a) : ℝ) := by
  obtain ⟨C,hC,ev⟩ := h
  obtain ⟨K,hK⟩ := eventually_atTop.mp ev
  let c : ℝ := min 1 (a-1)/2
  have cp : 0 < c := by dsimp [c]; positivity
  let B : ℝ := C/c
  have bp : 0 < B := div_pos hC cp
  refine ⟨B,bp,?_⟩
  filter_upwards [eventually_ge_atTop (max 1 K)] with l hl n
  have lpos : 1 ≤ l := le_trans (le_max_left _ _) hl
  have lK : K ≤ l := le_trans (le_max_right _ _) hl
  by_cases hn : l ≤ n
  · have term (i : ℕ) (hi : i ∈ Ico l n) :
        d i ≤ B * ((i:ℝ)^(1-a) - ((i+1:ℕ):ℝ)^(1-a)) := by
      have il : l ≤ i := (mem_Ico.mp hi).1
      have di := hK i (le_trans lK il)
      have step := mul_le_mul_of_nonneg_left (power_step a ha i (le_trans lpos il)) bp.le
      have cancel : B*c = C := by dsimp [B]; exact div_mul_cancel₀ _ (ne_of_gt cp)
      change B * (c * (i:ℝ)^(-a)) ≤ _ at step
      rw [← mul_assoc, cancel] at step
      exact le_trans di step
    calc
      (∑ i ∈ Ico l n, d i) ≤
          ∑ i ∈ Ico l n, B * ((i:ℝ)^(1-a) - ((i+1:ℕ):ℝ)^(1-a)) :=
        sum_le_sum term
      _ = B * ((l:ℝ)^(1-a) - (n:ℝ)^(1-a)) := by
        rw [← mul_sum, power_telescope a l n hn]
      _ ≤ B * (l:ℝ)^(1-a) := by
        have nonneg : 0 ≤ (n:ℝ)^(1-a) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        exact mul_le_mul_of_nonneg_left (sub_le_self _ nonneg) bp.le
  · have empty : Ico l n = ∅ := Ico_eq_empty_of_le (by omega)
    rw [empty, sum_empty]
    exact mul_nonneg bp.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end TritPrice
