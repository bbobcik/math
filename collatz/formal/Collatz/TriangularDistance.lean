module

public import Collatz.TritPrice

/-! Elementary triangular discrimination estimates, including zero masses.
Real division uses the usual convention that division by zero is zero. -/

@[expose] public section
noncomputable section
namespace TritPrice
open Finset

/-- The triangular cost between two nonnegative masses. -/
def triangleCost (a b : ℝ) := (a-b)^2/(a+b)

/-- Scaling both arguments scales the cost, also for zero scale or sum. -/
theorem triangle_scale (a b c : ℝ) :
    triangleCost (c*a) (c*b) = c * triangleCost a b := by
  by_cases hc : c = 0
  · simp [hc, triangleCost]
  · by_cases hab : a+b = 0
    · have h : c*a+c*b = 0 := by rw [← mul_add, hab, mul_zero]
      simp [triangleCost, hab, h]
    · unfold triangleCost
      have h : c*a+c*b ≠ 0 := by rw [← mul_add]; exact mul_ne_zero hc hab
      field_simp

/-- The triangular cost is nonnegative on nonnegative arguments. -/
private theorem triangle_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ triangleCost a b := by
  exact div_nonneg (sq_nonneg _) (add_nonneg ha hb)

/-- Weighted Cauchy-Schwarz controls the total variation by triangular cost. -/
theorem triangle_sum {ι : Type} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    (∑ i ∈ s, |u i - v i|)^2 ≤
      (∑ i ∈ s, (u i + v i)) * ∑ i ∈ s, triangleCost (u i) (v i) := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul s
  · intro i hi; exact add_nonneg (hu i hi) (hv i hi)
  · intro i hi; exact triangle_nonneg (hu i hi) (hv i hi)
  · intro i hi
    by_cases h : u i + v i = 0
    · have e : u i = 0 ∧ v i = 0 := by have := hu i hi; have := hv i hi; constructor <;> linarith
      simp [e.1,e.2,triangleCost]
    · rw [sq_abs]
      unfold triangleCost
      field_simp
      rfl

/-- Tangent at the mean, plus a quadratic error term. The factorization
behind this bound has numerator `x*(a+B)^2 + B*(a-B)^2`. -/
private theorem tangent {x a B : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hB : 0 ≤ B) :
    triangleCost x B ≤ triangleCost a B +
      (1-4*B^2/(a+B)^2)*(x-a) + (x-a)^2/a := by
  by_cases h : B = 0
  · subst B
    have tz (y : ℝ) : triangleCost y 0 = y := by
      by_cases hy : y = 0
      · simp [hy, triangleCost]
      · unfold triangleCost
        field_simp [hy]
        ring
    rw [tz x, tz a]
    have q : 0 ≤ (x-a)^2/a := div_nonneg (sq_nonneg _) ha.le
    norm_num
    linarith
  · have bp : 0 < B := lt_of_le_of_ne hB (Ne.symm h)
    have xp : 0 < x+B := by linarith
    have ap : 0 < a+B := by linarith
    let N := (x-a)^2 * (x*(a+B)^2+B*(a-B)^2)
    have nn : 0 ≤ N := by dsimp [N]; positivity
    have ident : (triangleCost a B + (1-4*B^2/(a+B)^2)*(x-a) + (x-a)^2/a -
        triangleCost x B) * (a*(a+B)^2*(x+B)) = N := by
      dsimp [triangleCost, N]
      field_simp
      ring
    have den : 0 < a*(a+B)^2*(x+B) := by positivity
    have prod : 0 ≤ (triangleCost a B + (1-4*B^2/(a+B)^2)*(x-a) +
        (x-a)^2/a - triangleCost x B) * (a*(a+B)^2*(x+B)) := by rw [ident]; exact nn
    have res := nonneg_of_mul_nonneg_left prod den
    linarith

/-- A zero mass against any mass contributes that mass. -/
private theorem triangle_zero (b : ℝ) : triangleCost 0 b = b := by
  by_cases h : b = 0
  · simp [h,triangleCost]
  · unfold triangleCost
    field_simp [h]
    ring

/-- The three-coordinate form of the split estimate. -/
private theorem scalar_split (x y z b : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hb : 0 ≤ b) :
    triangleCost x (b/3) + triangleCost y (b/3) + triangleCost z (b/3) ≤
      triangleCost (x+y+z) b +
        ((x-(x+y+z)/3)^2 / ((x+y+z)/3) +
         (y-(x+y+z)/3)^2 / ((x+y+z)/3) +
         (z-(x+y+z)/3)^2 / ((x+y+z)/3)) := by
  let a := (x+y+z)/3
  let B := b/3
  have an : 0 ≤ a := by dsimp [a]; positivity
  have bn : 0 ≤ B := by dsimp [B]; positivity
  by_cases ha : a = 0
  · have eq : x = 0 ∧ y = 0 ∧ z = 0 := by dsimp [a] at ha; constructor; linarith; constructor <;> linarith
    obtain ⟨rfl,rfl,rfl⟩ := eq
    simp only [sub_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_div, add_zero, triangle_zero]
    ring_nf
    rfl
  · have ap : 0 < a := lt_of_le_of_ne an (Ne.symm ha)
    have tx := tangent hx ap bn
    have ty := tangent hy ap bn
    have tz := tangent hz ap bn
    have sum : (x-a)+(y-a)+(z-a) = 0 := by dsimp [a]; ring
    have sc : 3 * triangleCost a B = triangleCost (x+y+z) b := by
      rw [← triangle_scale]
      congr 1 <;> dsimp [a,B] <;> ring
    change triangleCost x B + triangleCost y B + triangleCost z B ≤
      triangleCost (x+y+z) b + ((x-a)^2/a + (y-a)^2/a + (z-a)^2/a)
    have cancel : (1-4*B^2/(a+B)^2)*((x-a)+(y-a)+(z-a)) = 0 := by rw [sum,mul_zero]
    nlinarith only [tx,ty,tz,cancel,sc]

/-- Splitting a mass into three cells costs at most its aggregate cost plus
its squared distance from uniformity, with all zero cases included. -/
theorem triangle_split (u : ZMod 3 → ℝ) (hu : ∀ x, 0 ≤ u x) (b : ℝ) (hb : 0 ≤ b) :
    ∑ x, triangleCost (u x) (b/3) ≤ triangleCost (∑ x, u x) b +
      ∑ x, (u x - (∑ y, u y)/3)^2 / ((∑ y, u y)/3) := by
  simp only [sum_three]
  exact scalar_split (u 0) (u 1) (u 2) b (hu 0) (hu 1) (hu 2) hb

end TritPrice
