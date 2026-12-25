import Profile.Coefficients

/-!
# The constant term in the variance

The second coefficient in the variable w is a centered factorial
moment. To recover the ordinary variance we must also include the
first coefficient and subtract the square of the *actual* shift.
We verify this change of coordinates at finite depth first.

The errors in all three coefficients decay on the logarithmic-square
scale. The lower bound on the mass permits division uniformly even
when the root depends on the depth.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile

/-- Twice the second basis function is a quadratic with zero
binomial mean. The linear term accounts for the change from a
factorial moment to an ordinary one. -/
theorem basis_two (k : ℕ) :
    (fun i => 2 * basis k 2 i) = fun i => (center k i)^2 - center k i - (k:ℝ)*variance := by
  apply determined (t:=k)
  · funext i
    have h := congrFun (diff_basis k 1) i
    rw [basis_one,diff] at h
    simp only [diff,center,Nat.cast_succ] at h ⊢
    norm_num at h
    linarith
  · have h₁ : smooth k (center k) 0 = 0 := by rw [← basis_one]; exact mean_basis k 0
    have h₂ : smooth k (fun i => (center k i)^2) 0 = (k:ℝ)*variance := by
      cases k with
      | zero => simp [smooth,center]
      | succ k => rw [Nat.cast_succ,second_moment]
    have h₃ : smooth k (basis k 2) 0 = 0 := mean_basis k 1
    simp only [smooth_mul,h₃,mul_zero,smooth_sub,smooth_const,h₂,h₁,sub_zero,sub_self]

/-- Variance about the true mean of the empirical distribution.
The unit root hypothesis is used when interpreting uniform as a law. -/
def countVariance (k : ℕ) (x : ℤ) := uniform k x
  (fun i => ((i:ℝ) - uniform k x (fun j => (j:ℝ)))^2)

/-- Finite identity. No division by the limiting density has taken
place, and no small error has been multiplied by a growing mean. -/
theorem variance_finite (k : ℕ) (x : ℤ) (hx : ¬3 ∣ x) :
    countVariance k x = (k:ℝ)*variance + shift k x +
      2 * (levelCoefficient 2 k x / total k x) - (shift k x)^2 := by
  rw [countVariance,mean_eq k x hx]
  -- Use an affine test for everything left over after the quadratic
  -- part has been expressed in the centered basis.
  have he : (fun i : ℕ => ((i:ℝ) - ((k:ℝ)/4 + shift k x))^2) = fun i =>
      2 * basis k 2 i + (((k:ℝ)*variance + shift k x^2) + (1-2*shift k x)*center k i) := by
    funext i
    have hh := congrFun (basis_two k) i
    simp only [center] at hh ⊢
    linarith
  rw [uniform,he,hist_add,hist_mul,hist_affine]
  have hp := total_pos k x hx
  unfold levelCoefficient shift
  field_simp
  ring

/-- The order-two finite coefficient starts at zero at depth zero,
so its limiting value is uniformly bounded already by the tail there. -/
private theorem second_bounded :
    ∃ H : ℝ, 0 < H ∧ ∀ x : ℤ, ¬3 ∣ x → |coefficient 2 x / profile x| ≤ H := by
  obtain ⟨B,hB,h⟩ := coefficient_moment 0 2
  obtain ⟨a,_,ha,_,hp⟩ := profile_bounds
  refine ⟨B/a,by positivity,?_⟩
  intro x hx
  have he : |coefficient 2 x| ≤ B := by
    simpa [levelCoefficient,hist,pruned,paths,MathFind.Bridge.ones,basis_start] using h 0 x
  rw [abs_div,abs_of_pos (profile_pos _ hx)]
  exact div_le_div₀ hB.le he ha (hp x hx).1

/-- Uniform replacement of the normalized second coefficient.
Subtract before dividing so that only one denominator remains. -/
theorem normalized_second :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x →
      |levelCoefficient 2 k x / total k x - coefficient 2 x / profile x| ≤ B * rate c k := by
  obtain ⟨a,_,ha,_,ht⟩ := profile_bounds
  obtain ⟨A,r,hA,hr,_,h₀⟩ := uniform_total
  obtain ⟨B,c,hB,hc,_,h₁⟩ := coefficient_limit 2
  obtain ⟨H,hH,hh⟩ := second_bounded
  refine ⟨(B+H*A)/a,min c r,by positivity,by positivity,?_⟩
  intro k x hx
  have hp := profile_pos x hx
  have hu := total_pos k x hx
  have he : levelCoefficient 2 k x / total k x - coefficient 2 x / profile x =
      ((levelCoefficient 2 k x - coefficient 2 x) -
        coefficient 2 x / profile x * (total k x - profile x)) / total k x := by
    field_simp
    ring
  -- Keep the common denominator bounded below by a and reduce
  -- both rates to their minimum before applying the triangle bound.
  rw [he,abs_div,abs_of_pos hu,div_mul_eq_mul_div (B+H*A) a]
  have h₀' := (h₀ k x).trans (mul_le_mul_of_nonneg_left (weaken (min_le_right c r) k) hA.le)
  have h₁' := (h₁ k x).trans (mul_le_mul_of_nonneg_left (weaken (min_le_left c r) k) hB.le)
  have hj := rate_pos (min c r) k
  refine div_le_div₀ (by positivity) ?_ ha ((ht _ hx).2.2 k).1
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,add_mul,mul_assoc]
  exact add_le_add h₁' (mul_le_mul (hh x hx) h₀' (abs_nonneg _) hH.le)

/-- The constant term for the ordinary variance, with the same
uniform rate as for the mean. All terms refer to the unweighted
uniform distribution on legal words at that exact horizon. -/
theorem variance_law :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x →
      |countVariance k x - ((k:ℝ)*(3/16) + correction x +
        2 * (coefficient 2 x / profile x) - (correction x)^2)| ≤ B * rate c k := by
  obtain ⟨A,r,hA,hr,h₀⟩ := normalized_second
  obtain ⟨B,c,hB,hc,h₁⟩ := uniform_shift
  obtain ⟨H,hH,hh⟩ := correction_bound
  obtain ⟨D,hD,hd⟩ := shift_moment 0
  refine ⟨B*(1+2*H+D)+2*A,min c r,by positivity,by positivity,?_⟩
  intro k x hx
  have hs : |1-shift k x-correction x| ≤ 1+2*H+D := by
    have ht := hd k x hx
    rw [pow_zero,one_mul] at ht
    rw [abs_le] at ht ⊢
    have hi := abs_le.mp (hh x hx)
    constructor <;> linarith
  -- Factor the difference of the squares together with the linear
  -- term. Its extra multiplier stays bounded uniformly in k and x.
  have he := (h₁ k x hx).trans (mul_le_mul_of_nonneg_left (weaken (min_le_left c r) k) hB.le)
  have ho := (h₀ k x hx).trans (mul_le_mul_of_nonneg_left (weaken (min_le_right c r) k) hA.le)
  have hp := rate_pos (min c r) k
  rw [variance_finite k x hx,variance]
  rw [show (k:ℝ)*(3/16)+shift k x+2*(levelCoefficient 2 k x / total k x)-shift k x^2 -
      ((k:ℝ)*(3/16)+correction x+2*(coefficient 2 x / profile x)-correction x^2) =
      (shift k x - correction x)*(1-shift k x-correction x) +
        2*(levelCoefficient 2 k x / total k x - coefficient 2 x / profile x) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (add_le_add (mul_le_mul he hs (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left ho (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring)

end Collatz.Profile
