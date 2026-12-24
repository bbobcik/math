module

public import Collatz.RootedReader
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reward bounds from the distribution of root digits

A nonnegative test of the initial trits whose uniform average
is bounded can earn only sublinear expected log reward under a
full-rate stationary law. Apply this to every extreme maximizer.
-/

@[expose] public section
noncomputable section
namespace FiniteMean.Reader
open StationaryWords ObservedEntropy FiniteEntropy Real Finset Filter Topology
variable {X : Type} {B : ℕ} (R : Reader X B) (z : X → ℕ) {μ : Mean X}

/-- Compare the digit probabilities with the unnormalized reference
w divided by the number of possible labels. -/
theorem log_bound (h : R.Fixed μ) (root : R.Rooted z) (n : ℕ)
    (w : ZMod (3 ^ n) → ℝ) (pos : ∀ i, 0 < w i) {C : ℝ}
    (cap : ∑ i, w i ≤ (3 : ℝ) ^ n * C) :
    μ (fun x => log (w (z x))) ≤ n * log 3 - High.trits (R.law μ) n + C := by
  let p := digitLaw (R.law μ) n
  let a := fun x => (z x : ZMod (3 ^ n))
  have total : ∑ y, p y = 1 :=
    (hasSum_fintype _).unique (total_dist (digits n) (Word.total (R.restricted h).law n))
  have cell (y) : log (w y) * p y ≤ p y * (n * log 3) - negMulLog (p y) + w y / (3 : ℝ) ^ n := by
    have q : 0 < w y / (3 : ℝ) ^ n := div_pos (pos _) (by positivity)
    have nn : 0 ≤ loss (p y) (w y / (3 : ℝ) ^ n) := by
      by_cases e : p y = w y / (3 : ℝ) ^ n
      · simp [e, FiniteEntropy.loss, negMulLog_def]
      have hp : 0 ≤ p y := by
        unfold p
        rw [R.digits_mass z h root]
        exact (h.1.const 0).symm.le.trans (h.1.mono (constant _) (indicator _) (by
          intro x; split <;> norm_num))
      exact (strict_loss hp q e).le
    unfold FiniteEntropy.loss at nn
    rw [log_div (pos y).ne' (by positivity), log_pow] at nn
    have hp := (probability (digits n) (Word.total (R.restricted h).law n)
      (fun _ => ((R.restricted h).law.2.1 _).1) y).1
    change 0 ≤ p y at hp
    linarith
  rw [h.1.cells a (fun i => log (w i))]
  have le := sum_le_sum (s := univ) (fun i _ => cell i)
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, total, one_mul, div_eq_mul_inv] at le
  have cmp := (div_le_iff₀ (by positivity : 0 < (3 : ℝ) ^ n)).mpr
    (show ∑ i, w i ≤ C * 3 ^ n by rwa [mul_comm])
  rw [div_eq_mul_inv] at cmp
  refine le_trans (le_of_eq ?_) (le.trans (add_le_add_right cmp _))
  exact sum_congr rfl fun i _ => congrArg (log (w i) * ·) (R.digits_mass z h root n i).symm

/-- Exponential branching at a fixed stride forces positive residual rate. -/
theorem branching (h : R.Fixed μ) (root : R.Rooted z) {m : ℕ} (hm : 0 < m)
    {b d : ℝ} (hb : 0 < b)
    (cap : ∀ t (w : Word (m * t)) x, R.chance (Word.list (m * t) w) x ≤ exp (-(b * t - d))) :
    0 < rate StationaryWords.residual (R.law μ) := by
  have hp : R.law μ ∈ domain := ⟨_, R.bounded h⟩
  have low : Tendsto (fun t : ℕ => (b * t - d) / t) atTop (𝓝 b) := by
    have e : Tendsto (fun t : ℕ => d / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have a := tendsto_const_nhds (x := b) |>.sub e
    rw [sub_zero] at a
    apply a.congr'
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [sub_div, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr ht).ne']
  have le := le_of_tendsto_of_tendsto low (linear_limit (blocks.limit hp) hm)
    (Eventually.of_forall fun t => div_le_div_of_nonneg_right
      (R.residual_floor z h root (cap t)) (Nat.cast_nonneg _))
  exact pos_of_mul_pos_right (hb.trans_le le) (Nat.cast_nonneg _)

/-- Test rewards on blocks of m gaps. The additive overhead C is
independent of the horizon and disappears on division by t. -/
theorem uniform_reward (root : R.Rooted z) {m : ℕ} (hm : 0 < m)
    {b d : ℝ} (hb : 0 < b)
    (cap : ∀ t (w : Word (m * t)) x, R.chance (Word.list (m * t) w) x ≤ exp (-(b * t - d)))
    {f : X → ℝ} (hf : Simple f) {a C : ℝ}
    (tests : ∀ t : ℕ, ∃ w : ZMod (3 ^ (m * t)) → ℝ,
      (∀ y, 0 < w y) ∧ (∑ y, w y ≤ (3 : ℝ) ^ (m * t) * C) ∧
      ∀ x, (∑ i ∈ range (m * t), R.act^[i] f x) ≤ a * t + log (w (z x)))
    {c : ℝ} (margin : a < m * c) :
    ∀ᶠ n : ℕ in atTop, ∀ x : X, R.occupation (fun g => g x) n f < c := by
  apply R.uniform_extreme hf
  intro ν h ext
  have hp : R.law ν ∈ domain := ⟨_, R.bounded h⟩
  -- Branching keeps residual entropy positive, forcing maximal digit entropy.
  have full := full_trits hp ext (R.branching z h root hm hb cap)
  have le (t : ℕ) (ht : 0 < t) : (m : ℝ) * ν f + High.trits (R.law ν) (m * t) / t ≤
      a + m * log 3 + C / t := by
    have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    obtain ⟨w, pos, L, H⟩ := tests t
    have s := h.1.mono (simple_sum _ (R.finite_iterate hf))
      ((constant _).add (finite_test (fun x => (z x : ZMod (3 ^ (m * t)))) (fun i => log (w i)))) H
    rw [h.1.sum _ (R.finite_iterate hf), h.1.add (constant _)
      (finite_test (fun x => (z x : ZMod (3 ^ (m * t)))) (fun i => log (w i))), h.1.const] at s
    simp only [R.fixed_iterate h hf, sum_const, card_range, nsmul_eq_mul, Nat.cast_mul] at s
    have k := R.log_bound z h root _ w pos L
    rw [Nat.cast_mul] at k
    field_simp
    linarith
  have lim := (tendsto_const_nhds (x := (m : ℝ) * ν f)).add (linear_limit (trit_limit hp) hm)
  -- The test has a fixed overhead, so it disappears after division by the horizon.
  have err : Tendsto (fun t : ℕ => C / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have bound := le_of_tendsto_of_tendsto lim (tendsto_const_nhds.add err)
    ((eventually_gt_atTop 0).mono le)
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  linarith [mul_le_mul_of_nonneg_left full (Nat.cast_nonneg m)]

end FiniteMean.Reader
