module

public import Collatz.PrefixMaximum
public import Collatz.SummableErrors
public import Collatz.DepthMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Polynomial decay on a dyadic subsequence becomes geometric decay.
The numerical slack in the clock estimate absorbs both logarithmic
factors in the maximal inequality. Thus the ordinary pointwise rate
proved here also works without the logarithmic factor in DepthAlmost. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open MeasureTheory Filter Finset Real Topology StationaryWords Quarter

/-- A power error at the left endpoint of the j-th dyadic scale. -/
def dyadicRate (a : ℝ) (j : ℕ) := ((2:ℝ)^j)^(-a)

/-- Convert a polynomial in the endpoint to a geometric in its index. -/
theorem dyadic_eq (a : ℝ) (j : ℕ) : dyadicRate a j = ((2:ℝ)^(-a))^j := by
  rw [dyadicRate,← Real.rpow_natCast_mul (by norm_num),mul_comm,
    Real.rpow_mul_natCast (by norm_num)]

/-- Power errors on two factors add their exponents. -/
theorem dyadic_mul (a b : ℝ) (j : ℕ) :
    dyadicRate a j * dyadicRate b j = dyadicRate (a+b) j := by
  rw [dyadicRate,dyadicRate,dyadicRate,← Real.rpow_add (by positivity),neg_add]

/-- A fixed power saving pays for any quadratic loss in the scale
index. Only errors beyond an arbitrary starting scale are needed. -/
theorem dyadic_ae {g : ℕ → TernaryUnit → ℝ} (ig : ∀ j, Integrable (g j) uniformUnits)
    (pos : ∀ j x, 0 ≤ g j x) {a b C : ℝ} (lt : a < b)
    (mean : ∀ᶠ j : ℕ in atTop, (∫ x, g j x ∂uniformUnits) ≤
      C * ((j:ℝ)+8)^2 * dyadicRate b j) :
    ∀ᵐ x ∂uniformUnits, ∀ᶠ j : ℕ in atTop, g j x ≤ dyadicRate a j := by
  apply ae_eventually_le ig pos (fun _ => by unfold dyadicRate; positivity)
  have small : ‖(2:ℝ)^(-(b-a))‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  apply Summable.of_norm_bounded_eventually
    ((summable_pow_mul_geometric_of_norm_lt_one 2 small).mul_left (81*|C|))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [mean,eventually_ge_atTop 1] with j h one
  have p : 0 < dyadicRate a j := by unfold dyadicRate; positivity
  have c : C ≤ |C| := le_abs_self C
  have j' : (1:ℝ) ≤ j := by exact_mod_cast one
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (integral_nonneg (pos j)) p.le)]
  apply (div_le_iff₀ p).mpr
  apply h.trans
  rw [← dyadic_eq (b-a),← mul_assoc,mul_assoc _ (dyadicRate _ _),dyadic_mul,sub_add_cancel]
  have hn : 0 ≤ dyadicRate b j := by unfold dyadicRate; positivity
  refine mul_le_mul_of_nonneg_right ?_ hn
  have le : ((j:ℝ)+8)^2 ≤ 81*(j:ℝ)^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left le (abs_nonneg C),
    mul_le_mul_of_nonneg_right c (sq_nonneg ((j:ℝ)+8))]

/-- The levels selected to control each block of tick depths. -/
def highLevels (j : ℕ) := Ico (2^j) (2^(j+6))

/-- The selected levels start at positive precision. -/
theorem high_pos (j i : ℕ) (h : i ∈ highLevels j) : 1 ≤ i :=
  le_trans (by positivity : 0 < (2:ℕ)^j) (mem_Ico.mp h).1

/-- With one fixed mask, all clock prefixes in the dyadic block
eventually satisfy the same power estimate, almost surely. -/
theorem ae_prefix {a b : ℝ} (ha : 0 < a) (lt : a < b) (d : DigitDecay b) (r : ℕ → ℕ) {M : ℝ} (hm : 0 ≤ M) :
    ∀ᵐ x ∂uniformUnits, ∀ᶠ j : ℕ in atTop, ∀ k ≤ 2^(j+7),
      |∑ s ∈ range k, clockSum r M (highLevels j) s x| ≤ dyadicRate a j := by
  obtain ⟨C,p,t⟩ := d.tail (ha.trans lt)
  let g (j) := prefixBound (j+7) (clockSum r M (highLevels j))
  have energy (j : ℕ) := maximal_energy r hm (highLevels j) (high_pos j) (j+7)
  have ig (j) : Integrable (g j) uniformUnits := (energy j).1
  have ep : ∀ᵐ x ∂uniformUnits, ∀ᶠ j : ℕ in atTop, g j x ≤ dyadicRate (2*a) j := by
    apply dyadic_ae ig (fun j => prefix_nonneg _ _) (b := 2*b) (C := M*2*C) (by linarith)
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually t]
      with j hj
    apply (energy j).2.trans
    have e := hj (2^(j+6))
    push_cast at e ⊢
    unfold dyadicRate highLevels
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left e (by norm_num)) hm) (sq_nonneg _))
    exact le_of_eq (by ring)
  filter_upwards [ep] with x hx
  filter_upwards [hx] with j hj k hk
  apply le_of_sq_le_sq _ (by unfold dyadicRate; positivity)
  rw [sq_abs,sq (dyadicRate _ _),dyadic_mul,show a+a=2*a by ring]
  exact (prefix_le _ _ hk).trans hj

end Collatz.InverseTree
