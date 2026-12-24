module

public import Collatz.ClockMoments
public import Collatz.ClockGroups
public import Collatz.LevelDensity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Truncate the clock at eight ticks per gap. The discarded mass is
controlled by its variance; the retained first absolute and square-root
moments grow only as the square root of the number of gaps. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset Filter MeasureTheory StationaryWords StationaryWords.High
open StationaryWords.Quarter

/-- Stationary density omitted by the finite clock cutoff. -/
def clockRemainder (l : ℕ) (x : TernaryUnit) :=
  stationaryMass.level l x - ∑ s ∈ range (8*l+1), clockProfile l s x

/-- Clock displacement and square-root cost retained below the cutoff. -/
def clockSpread (l : ℕ) (x : TernaryUnit) :=
  ∑ s ∈ range (8*l+1), clockProfile l s x * (|(l:ℝ) - (s:ℝ)/4| + Real.sqrt s)

/-- Every time profile is nonnegative. -/
private theorem profile_nonneg (l s : ℕ) (x : TernaryUnit) : 0 ≤ clockProfile l s x :=
  mul_nonneg (clock_nonneg _ _ _) (scale_pos _).le

/-- The selected clock masses are disjoint parts of the stationary cylinder. -/
theorem remainder_nonneg (l : ℕ) (x : TernaryUnit) : 0 ≤ clockRemainder l x := by
  unfold clockRemainder clockProfile TernaryMass.level
  rw [← sum_mul]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (clock_domination _ _ _) (scale_pos _).le)

/-- Every summand in the spread is nonnegative. -/
theorem spread_nonneg (l : ℕ) (x : TernaryUnit) : 0 ≤ clockSpread l x := by
  unfold clockSpread
  exact sum_nonneg fun s _ => mul_nonneg (profile_nonneg _ _ _) (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))

/-- Finite-level clock profiles are integrable. -/
private theorem profile_int (l s : ℕ) : Integrable (clockProfile l s) uniformUnits :=
  integrable_level l (fun z => clockMass s l z * unitScale l) _

/-- The finite clock remainder is integrable. -/
theorem remainder_int (l : ℕ) : Integrable (clockRemainder l) uniformUnits := by
  unfold clockRemainder
  exact (stationaryMass.integrable l).sub (integrable_finsetSum _ (fun s _ => profile_int l s))

/-- The finite clock spread is integrable. -/
theorem spread_int (l : ℕ) : Integrable (clockSpread l) uniformUnits := by
  unfold clockSpread
  exact integrable_finsetSum _ (fun s _ => (profile_int l s).mul_const _)

/-- A positive-depth stationary density has total mean one. -/
private theorem level_mean {l : ℕ} (hl : 1 ≤ l) :
    (∫ x, stationaryMass.level l x ∂uniformUnits) = 1 := by
  have h := stationaryMass.test_level hl (fun _ => 1)
  simpa using h

/-- The integral of the remainder is one minus the retained clock mass. -/
private theorem remainder_exact {l : ℕ} (hl : 1 ≤ l) :
    (∫ x, clockRemainder l x ∂uniformUnits) =
      1 - ∑ s ∈ range (8*l+1), (∫ x, clockProfile l s x ∂uniformUnits) := by
  unfold clockRemainder
  rw [integral_sub (stationaryMass.integrable l)
    (integrable_finsetSum _ (fun s _ => profile_int l s)),
    integral_finsetSum _ (fun s _ => profile_int l s), level_mean hl]

/-- The probability of a clock value in the uniform-unit average. -/
private def clockProb (l s : ℕ) := ∫ x, clockProfile l s x ∂uniformUnits

/-- Clock probabilities are nonnegative. -/
private theorem prob_nonneg {l : ℕ} (hl : 1 ≤ l) (s : ℕ) : 0 ≤ clockProb l s := by
  rw [clockProb, clock_mean hl]
  exact (source.sample l).weight_pos time s

/-- Beyond eight ticks per gap, the variance bounds the discarded mean by
`1/l`. The argument also allows a nonzero mass at the cutoff itself. -/
theorem remainder_mean {l : ℕ} (hl : 1 ≤ l) :
    (∫ x, clockRemainder l x ∂uniformUnits) ≤ 1/(l:ℝ) := by
  let p := clockProb l
  let v (s : ℕ) := p s * ((s:ℝ)-4*l)^2
  let N := 8*l+1
  have lp : 0 < (l:ℝ) := by exact_mod_cast (by omega : 0 < l)
  have mass : HasSum p 1 := clock_average hl
  have var : HasSum v (12*l:ℝ) := clock_variance hl
  have vn (s : ℕ) : 0 ≤ v s := mul_nonneg (prob_nonneg hl s) (sq_nonneg _)
  have cut : (∑ s ∈ range N, p s) + ∑' i, p (i+N) = 1 := by
    rw [mass.summable.sum_add_tsum_nat_add, mass.tsum_eq]
  have vsum : (∑ s ∈ range N, v s) + ∑' i, v (i+N) = 12*l := by
    rw [var.summable.sum_add_tsum_nat_add, var.tsum_eq]
  have tail : (∑' i, v (i+N)) ≤ 12*l := by
    have pre : 0 ≤ ∑ s ∈ range N, v s := sum_nonneg fun s _ => vn s
    linarith
  have term (i : ℕ) : p (i+N) ≤ v (i+N) / (16*(l:ℝ)^2) := by
    have si : (8:ℝ)*l ≤ (i+N:ℕ) := by dsimp [N]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) i]
    have d : 4*(l:ℝ) ≤ ((i+N:ℕ):ℝ)-4*l := by linarith
    have sq : 16*(l:ℝ)^2 ≤ (((i+N:ℕ):ℝ)-4*l)^2 := by nlinarith
    have pp := prob_nonneg hl (i+N)
    have den : 0 < 16*(l:ℝ)^2 := by positivity
    apply (le_div_iff₀ den).2
    dsimp [v]
    nlinarith [mul_nonneg pp (sub_nonneg.mpr sq)]
  have pm : Summable (fun i => p (i+N)) := (summable_nat_add_iff N).2 mass.summable
  have vm : Summable (fun i => v (i+N)) := (summable_nat_add_iff N).2 var.summable
  have vs : Summable (fun i => v (i+N)/(16*(l:ℝ)^2)) := vm.div_const _
  have bound := Summable.tsum_le_tsum term pm vs
  rw [tsum_div_const] at bound
  have final : (∑' i, p (i+N)) ≤ 1/(l:ℝ) := by
    apply bound.trans
    have den : 0 < 16*(l:ℝ)^2 := by positivity
    apply le_trans ((div_le_div_iff_of_pos_right den).2 tail)
    have : 0 < (l:ℝ) := lp
    apply (div_le_div_iff₀ den lp).2
    nlinarith [sq_nonneg ((l:ℝ)-1)]
  rw [remainder_exact hl]
  change 1 - ∑ s ∈ range N, p s ≤ 1/(l:ℝ)
  linarith

/-- The expected clock is four ticks per gap. -/
private theorem first_moment {l : ℕ} (hl : 1 ≤ l) :
    HasSum (fun s => clockProb l s * (s:ℝ)) (4*l:ℝ) := by
  have h := High.clock_mean Quarter.member l
  rw [Quarter.mean_four] at h
  convert h using 1
  · funext s
    rw [clockProb, clock_mean hl]
    rfl
  · ring

/-- Weighted finite Cauchy-Schwarz, with zero weights allowed. -/
private theorem weighted_square (S : Finset ℕ) (p f : ℕ → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) :
    (∑ i ∈ S, p i*f i)^2 ≤ (∑ i ∈ S, p i) * ∑ i ∈ S, p i*(f i)^2 := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul S hp
    (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _))
  intro i hi
  exact le_of_eq (by ring)

/-- The retained spread is controlled by the clock's first two moments. -/
theorem spread_mean {l : ℕ} (hl : 1 ≤ l) :
    (∫ x, clockSpread l x ∂uniformUnits) ≤ 5*Real.sqrt l := by
  let p := clockProb l
  let S := range (8*l+1)
  let dev (s : ℕ) := |(l:ℝ)-(s:ℝ)/4|
  let rt (s : ℕ) := Real.sqrt s
  have pn (s : ℕ) : 0 ≤ p s := prob_nonneg hl s
  have mass : HasSum p 1 := clock_average hl
  have variance : HasSum (fun s : ℕ => p s * ((s:ℝ)-4*l)^2) (12*l:ℝ) :=
    clock_variance hl
  have p0 : (∑ s ∈ S, p s) ≤ 1 := by
    have h := mass.summable.sum_le_tsum S (fun s _ => pn s)
    rw [mass.tsum_eq] at h
    exact h
  have p1 : (∑ s ∈ S, p s * (s:ℝ)) ≤ 4*l := by
    have h := (first_moment hl).summable.sum_le_tsum S
      (fun s _ => mul_nonneg (pn s) (Nat.cast_nonneg _))
    rw [(first_moment hl).tsum_eq] at h
    exact h
  have p2 : (∑ s ∈ S, p s * (dev s)^2) ≤ (l:ℝ) := by
    have h := variance.summable.sum_le_tsum S
      (fun s _ => mul_nonneg (pn s) (sq_nonneg _))
    rw [variance.tsum_eq] at h
    have e : (∑ s ∈ S, p s * (dev s)^2) =
        (∑ s ∈ S, p s * ((s:ℝ)-4*l)^2)/16 := by
      rw [sum_div]
      apply sum_congr rfl
      intro s _
      dsimp [dev]
      rw [sq_abs]
      ring
    rw [e]
    linarith
  have cs1 := weighted_square S p dev (fun s _ => pn s)
  have cs2 := weighted_square S p rt (fun s _ => pn s)
  have w0 : 0 ≤ ∑ s ∈ S, p s := sum_nonneg fun s _ => pn s
  have w1 : 0 ≤ ∑ s ∈ S, p s * (dev s)^2 :=
    sum_nonneg fun s _ => mul_nonneg (pn s) (sq_nonneg _)
  have w2 : 0 ≤ ∑ s ∈ S, p s * (s:ℝ) :=
    sum_nonneg fun s _ => mul_nonneg (pn s) (Nat.cast_nonneg _)
  have r2 : (∑ s ∈ S, p s*(rt s)^2) = ∑ s ∈ S, p s*(s:ℝ) := by
    apply sum_congr rfl
    intro s _
    simp [rt, Real.sq_sqrt (Nat.cast_nonneg s)]
  rw [r2] at cs2
  have root : 0 ≤ Real.sqrt (l:ℝ) := Real.sqrt_nonneg _
  have rootsq : (Real.sqrt (l:ℝ))^2 = l := Real.sq_sqrt (Nat.cast_nonneg l)
  have b1 : (∑ s ∈ S, p s*dev s) ≤ Real.sqrt l := by
    have nn := mul_nonneg (sub_nonneg.mpr p0) w1
    nlinarith
  have b2 : (∑ s ∈ S, p s*rt s) ≤ 2*Real.sqrt l := by
    have nn := mul_nonneg (sub_nonneg.mpr p0) w2
    nlinarith
  have integral : (∫ x, clockSpread l x ∂uniformUnits) =
      (∑ s ∈ S, p s*dev s) + ∑ s ∈ S, p s*rt s := by
    unfold clockSpread
    rw [integral_finsetSum _ (fun s _ => (profile_int l s).mul_const _)]
    simp_rw [integral_mul_const]
    change (∑ s ∈ S, p s*(dev s+rt s)) = _
    simp only [mul_add, sum_add_distrib]
  rw [integral]
  linarith

end Collatz.InverseTree
