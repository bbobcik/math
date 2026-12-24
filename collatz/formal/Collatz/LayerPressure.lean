module

public import Collatz.MovingBudget
public import Collatz.FiniteTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite layer fixes m odd steps at depth k. Its paths have equal
weight w^m. A large layer gives a simultaneous collection of block
tests for its uniformly rotated sample. This applies to any subfamily
with the same initial residue. -/

@[expose] public section
noncomputable section
namespace StationaryWords.Tilt
open Collatz.InverseTree Filter Real
variable (D : Tilt)

/-- The boundary error and loss from restricting the family together
cost at most (n+1)η per tick. -/
theorem tests_of_layer {J : Type} [Fintype J] [Nonempty J] {k m N : ℕ} [NeZero m]
    (U : J → Word m) (hk : 0 < k) (hm : N ≤ m)
    (limit : ∀ j, Word.ticks m (U j) ≤ k) (inj : Function.Injective U)
    (same : ∀ a b, digits m (U a) = digits m (U b))
    {r η : ℝ} (large : exp ((r-η)*k) ≤ D.w^m * (Fintype.card J : ℝ))
    (edge : ∀ n ≤ N, 2*(n:ℝ)^2*log k ≤ η*k) :
    D.Tests r N η ((k:ℝ)/m) (CyclicSample.law U) := by
  have pm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have size := (le_log_iff_exp_le ((exp_pos _).trans_le large)).mpr large
  rw [log_mul (pow_pos D.pos m).ne' (Nat.cast_pos.mpr Fintype.card_pos).ne',log_pow] at size
  intro n hn
  have budget := CyclicSample.estimate U hk limit inj same (hn.trans hm)
  apply (mul_le_mul_iff_right₀ pm).mp
  have eq : (m:ℝ)*(k/m:ℝ) = k := mul_div_cancel₀ _ pm.ne'
  have step : (m:ℝ) * (n * (r*(k/m:ℝ) - log D.w) - (n+1)*η*(k/m:ℝ)) =
      n*((r-η)*k - m*log D.w) - η*k := by
    conv_rhs => rw [← eq]
    ring
  rw [step]
  linarith [edge n hn, mul_le_mul_of_nonneg_left size (Nat.cast_nonneg (α := ℝ) n)]

/-- A near-maximal layer has approximately the predicted number of
occurrences per tick, averaged over histories and cyclic phases. The
window threshold is uniform in the size of the family and its root. -/
theorem large_layer {r ε : ℝ} (hr : D.t ≤ r) (u : List ℕ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < r ∧ ∀ᶠ k : ℕ in atTop,
      ∀ (m : ℕ) [NeZero m] (_ : m ≤ k) (J : Type) [Fintype J] [Nonempty J] (U : J → Word m),
      (∀ j, Word.ticks m (U j) ≤ k) → Function.Injective U →
      (∀ a b, digits m (U a) = digits m (U b)) →
      exp ((r-η)*k) ≤ D.w^m * (Fintype.card J : ℝ) →
      r = D.t ∧ |m*CyclicSample.law U u - k*(D.p*D.law u)| ≤ ε*k := by
  obtain ⟨N,d,hd,force⟩ := D.finite_test hr u he
  let η := min d (D.t/8)
  have pay : η ≤ D.t/8 := min_le_right _ _
  have small : η ≤ d := min_le_left _ _
  have pos : 0 < η := lt_min hd (by linarith [D.t_pos])
  refine ⟨η,pos,by linarith [D.t_pos],?_⟩
  have high : ∀ᶠ k : ℕ in atTop, D.ceiling*N < (k:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [eventually_gt_atTop 0,high,boundary_cost (b := 1) (by decide)
    (max N 1) pos] with k hk late edge m inst mk J jc ne U limit inj same large
  simp only [one_mul] at edge
  have pm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have h := CyclicSample.bounded U limit
  have one := D.tests_of_layer U hk (show 1 ≤ m from NeZero.pos m) limit inj same large
    (fun n hn => edge n (hn.trans (le_max_right ..)))
  have cap := D.confine h hr pay one
  -- The one-symbol estimate now ensures that the larger windows fit.
  have enough : N ≤ m := by
    have low := (div_le_iff₀ pm).mp cap
    have pc : 0 < D.ceiling := (div_pos (Nat.cast_pos.mpr hk) pm).trans_le cap
    by_contra! hlt
    linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlt.le) pc.le]
  have tests := D.tests_of_layer U hk enough limit inj same large
    (fun n hn => edge n (hn.trans (le_max_left ..)))
  obtain ⟨eq,near⟩ := force _ _ h cap (by
    intro n hn
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ (n:ℝ)+1))
      (by positivity : 0 ≤ (k:ℝ)/m)) _) (tests n hn))
  refine ⟨eq,?_⟩
  have e : (m:ℝ)*(CyclicSample.law U u - k/m*D.p*D.law u) =
      m*CyclicSample.law U u - k*(D.p*D.law u) := by
    rw [mul_sub,← mul_assoc,← mul_assoc,mul_div_cancel₀ _ pm.ne',mul_assoc]
  rw [← e,abs_mul,abs_of_pos pm]
  exact (mul_le_mul_of_nonneg_left near.le pm.le).trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr mk) he.le)

end StationaryWords.Tilt
