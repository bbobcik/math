import Profile.Bins
import Profile.Completion

/-!
# Limiting coefficients at every fixed order

The coefficient of w^j in D_k(1+w)/(1+w/4)^k is the integral
of basis k j against the actual, unnormalized histogram. Changing
k by one changes this integral only by a defect. The basis grows
at most polynomially on that defect's support, so the change is
still summable, with rapid decay of the tail.

The construction in Basis uses real functions, never an infinite
series evaluated away from the origin. At any fixed order the
coefficient is therefore meaningful without a radius of convergence.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open Filter Finset Real
open scoped Topology

/-- Finite coefficient at order j. The second index is the depth.
The level mass has not been divided out. -/
def levelCoefficient (j k : ℕ) (x : ℤ) := hist k x (basis k j)

/-- Limiting coefficient f_j. Its existence with a quantitative
estimate is proved in coefficient_limit below. -/
def coefficient (j : ℕ) (x : ℤ) := limUnder atTop (fun k => levelCoefficient j k x)

/-- The first two limiting coefficients were already identified
as the mass f and the unnormalized centered first moment J. -/
theorem first_coefficients : coefficient 0 = profile ∧ coefficient 1 = first := by
  refine ⟨rfl,?_⟩
  funext x
  simp only [coefficient,levelCoefficient,basis_one,first,centered]

/-- Difference of coefficients at adjacent depths. The use of a
basis depending on the depth makes the independent part cancel
even before passing to the limit. -/
theorem coefficient_step {B c : ℝ} (hB : 0 < B) (hc : 0 < c) (hb : OneStep B c)
    (j k : ℕ) (x : ℤ) :
    |levelCoefficient j (k+1) x - levelCoefficient j k x| ≤
      2^j * B * exp ((j:ℝ)^2 / (2*c)) * rate (c/2) k := by
  have he := defect_le hb k x (basis (k+1) j)
    (by positivity : 0 < (2 * ((k+1:ℕ):ℝ))^j) (basis_bound _ _)
  rw [defect,next_basis,mul_pow,Nat.cast_succ] at he
  refine he.trans ?_
  have hp := rate_pos c k
  -- Keep 2^j outside. Absorb the remaining power of k+1 into
  -- half the exponent in the decay at cut k.
  calc
    _ = 2^j * B * (((k:ℝ)+1)^j * rate c k) := by ring
    _ ≤ 2^j * B * ((2+(k:ℝ))^j * rate c k) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith : (k:ℝ)+1 ≤ 2+k) j) hp.le) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc (2^j * B)]
      exact mul_le_mul_of_nonneg_left (rate_weight hc _ k) (by positivity)

/-- Both convergence and its error bound are uniform in the root.
At nonunits all of the coefficients vanish. -/
theorem coefficient_limit (j : ℕ) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      (∀ x, Tendsto (fun k => levelCoefficient j k x) atTop (𝓝 (coefficient j x))) ∧
      ∀ k x, |levelCoefficient j k x - coefficient j x| ≤ B * rate c k := by
  obtain ⟨B,c,hB,hc,h⟩ := one_step
  obtain ⟨f,K,hK,hf,he⟩ := limit_of_steps (levelCoefficient j) (by positivity) (by positivity)
    (coefficient_step hB hc h j)
  have heq : coefficient j = f := funext fun x => (hf x).limUnder_eq
  rw [heq]
  exact ⟨K,c/2/2,hK,by positivity,hf,he⟩

/-- Finite depth n only uses n+1 ternary digits. Two roots sharing
these digits have a common approximation to the limiting coefficient. -/
theorem coefficient_modulus (j : ℕ) : Modulus (coefficient j) := by
  obtain ⟨B,c,hB,hc,_,h⟩ := coefficient_limit j
  refine ⟨2*B,c,by positivity,hc,?_⟩
  intro n x y _ _ hd
  have he : levelCoefficient j n x = levelCoefficient j n y :=
    pruned_periodic n hd (fun w => basis n j (MathFind.Bridge.ones w))
  have hl := abs_le.mp (h n x)
  have hr := abs_le.mp (h n y)
  rw [he] at hl
  exact abs_le.mpr (by constructor <;> linarith)

/-- In particular, each coefficient extends continuously to the
entire compact group and agrees at every integer unit. -/
theorem continuous_coefficient (j : ℕ) :
    Continuous (onUnits (coefficient j)) ∧ ∀ x : Ternary.Critical.Target,
      onUnits (coefficient j) (embed x) = coefficient j x.val :=
  ⟨(coefficient_modulus j).continuous,(coefficient_modulus j).at_integer⟩

/-- The coefficient errors remain bounded after multiplication by
an arbitrary fixed power of the smoothing width. -/
theorem coefficient_moment (m j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k x, width k^m * |levelCoefficient j k x - coefficient j x| ≤ C := by
  obtain ⟨B,c,hB,hc,_,h⟩ := coefficient_limit j
  obtain ⟨C,hC,he⟩ := width_rate hB hc m
  exact ⟨C,hC,fun k x =>
    (mul_le_mul_of_nonneg_left (h k x) (pow_nonneg (width_pos k).le m)).trans (he k)⟩

/-- Expand the error on a test into the actual histogram minus a
sum of r terms. We insert each coefficient under the finite integral
before taking any absolute values. -/
theorem finite_terms (r k : ℕ) (x : ℤ) (Z : ℕ → ℝ) :
    errorAt r k x Z = hist k x Z -
      ∑ j ∈ range r, smooth k (delta j Z) 0 * levelCoefficient j k x := by
  unfold errorAt trim
  rw [hist_sub]
  congr 1
  induction r with
  | zero => simp [hist,pruned]
  | succ r ih =>
    simp only [sum_range_succ,hist_add,ih,hist_mul,levelCoefficient]

end Collatz.Profile
