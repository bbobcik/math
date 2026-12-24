module

public import Collatz.LabelKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lifting a component to the underlying states

Lift a stationary component of the observed law back to the
state space. Weight the state at time n by the prefix likelihood ratio
and then take the mean of the next n time steps.
-/

@[expose] public section
noncomputable section
namespace FiniteMean.Reader
open StationaryWords Component Finset Filter Topology
variable {X : Type} {B : ℕ} (R : Reader X B) {μ : Mean X} {q : Law} {C : ℝ}

/-- Select the state after the prefix, keeping its conditional distribution. -/
def selected (μ : Mean X) (q : Law) (n : ℕ) : Mean X :=
  fun f => ∑ w ∈ alphabet B n, density (R.law μ) q w * μ (R.read w f)

/-- Terminal rewards add linearly even when restricted to a prescribed read. -/
theorem read_add (w : List ℕ) {f g : X → ℝ} (hf : Simple f) (hg : Simple g) :
    R.read w (fun x => f x + g x) = fun x => R.read w f x + R.read w g x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext x
    simp only [read, ih]
    rw [show R.act (fun x => R.read w f x + R.read w g x) x =
      R.act (R.read w f) x + R.act (R.read w g) x from
      (R.prob x).add (R.simple_read w hf) (R.simple_read w hg), mul_add]

/-- Weighting by the prefix likelihood ratio gives a normalized state distribution. -/
theorem selected_prob (h : Prob μ) (d : Component B (R.law μ) q C) (n : ℕ) :
    Prob (R.selected μ q n) := by
  constructor
  · intro c
    have eq (w : List ℕ) : density (R.law μ) q w * μ (R.read w (fun _ => c)) = c * q w := by
      have e := R.read_scale w c (constant 1)
      simp only [mul_one] at e
      rw [e, h.scale c (R.simple_read w (constant 1)), ← d.times w]
      unfold law chance
      ring
    simp only [selected, eq, ← mul_sum, d.part.total, mul_one]
  · intro f g hf hg le
    exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
      (h.mono (R.simple_read w hf) (R.simple_read w hg) (R.read_mono w hf hg le)) (d.positive w)
  · intro f g hf hg
    unfold selected
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro w _
    rw [R.read_add w hf hg, h.add (R.simple_read w hf) (R.simple_read w hg), mul_add]
  intro c f hf
  unfold selected
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  rw [R.read_scale w c hf, h.scale _ (R.simple_read w hf), mul_left_comm]

/-- Allow i unconstrained transitions between the observed prefix and the tested word. -/
theorem future (h : Prob μ) (u w : List ℕ) (i : ℕ) :
    μ (R.read u (R.act^[i] (R.chance w))) =
      ∑ v ∈ alphabet B i, R.law μ (u ++ v ++ w) := by
  rw [← R.forget i (R.simple_chance w),
    R.read_sum u _ (fun v => R.simple_read v (R.simple_chance w)),
    h.sum _ (fun v => R.simple_read u (R.simple_read v (R.simple_chance w)))]
  simp only [law, chance, read_append]

/-- At every cylinder the occupations converge to the selected law. -/
theorem selected_limit (h : Prob μ) (d : Component B (R.law μ) q C) (w : List ℕ) :
    Tendsto (fun n => R.occupation (R.selected μ q n) n (R.chance w)) atTop (𝓝 (q w)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [d.later he, eventually_gt_atTop 0] with n near hn
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  have a (i : ℕ) : |R.selected μ q n (R.act^[i] (R.chance w)) - q w| < ε := by
    simp only [selected, R.future h]
    exact near i w
  have c (z : ℝ) : (n : ℝ) * z = ∑ _i ∈ range n, z := by simp
  rw [Real.dist_eq, Kernel.occupation, div_sub' pos.ne', abs_div, abs_of_pos pos,
    div_lt_iff₀ pos, mul_comm ε, c ε, c (q w), ← sum_sub_distrib]
  exact lt_of_le_of_lt (abs_sum_le_sum_abs ..)
    (sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hn.ne') (fun i _ => a i))

/-- Stationarity removes any finite delay before evaluating the observable. -/
theorem fixed_iterate (h : R.Fixed μ) {f : X → ℝ} (hf : Simple f) (n : ℕ) :
    μ (R.act^[n] f) = μ f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', h.2 _ (R.finite_iterate hf n), ih]

/-- Every bounded reward vanishes on a prefix of probability zero. -/
theorem null_read (h : Prob μ) {w : List ℕ} (zero : R.law μ w = 0)
    {f : X → ℝ} (hf : Simple f) : μ (R.read w f) = 0 := by
  have eq (c : ℝ) : μ (R.read w (fun _ => c)) = 0 := by
    have e := R.read_scale w c (constant 1)
    simp only [mul_one] at e
    rw [e, h.scale _ (R.simple_read w (constant 1))]
    exact mul_eq_zero_of_right _ zero
  obtain ⟨a, b, t⟩ := hf.bounds
  exact le_antisymm
    ((h.mono (R.simple_read w hf) (R.simple_read w (constant b))
      (R.read_mono w hf (constant b) fun x => (t x).2)).trans_eq (eq b))
    ((eq a).symm.le.trans (h.mono (R.simple_read w (constant a)) (R.simple_read w hf)
      (R.read_mono w (constant a) hf fun x => (t x).1)))

/-- Complementary selections recover the stationary expectation exactly
at every prefix length, before passing to any limit. -/
theorem mix (h : R.Fixed μ) {r : Law} {t : ℝ}
    (blend : ∀ w, R.law μ w = t * q w + (1 - t) * r w) {f : X → ℝ} (hf : Simple f) (n : ℕ) :
    t * R.selected μ q n f + (1 - t) * R.selected μ r n f = μ f := by
  unfold selected
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine Eq.trans ?_ (R.fixed_iterate h hf n)
  rw [← R.forget n hf, h.1.sum _ (fun w => R.simple_read w hf)]
  apply sum_congr rfl
  intro w _
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  by_cases z : R.law μ w = 0
  · rw [R.null_read h.1 z hf, mul_zero]
  unfold density
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← blend, div_self z, one_mul]

/-- A mixture of output laws yields matching averages of the selected state occupations. -/
theorem mix_occupation (h : R.Fixed μ) {r : Law} {t : ℝ}
    (blend : ∀ w, R.law μ w = t * q w + (1 - t) * r w) {f : X → ℝ} (hf : Simple f)
    {n : ℕ} (hn : 0 < n) :
    t * R.occupation (R.selected μ q n) n f + (1 - t) * R.occupation (R.selected μ r n) n f = μ f :=
        by
  unfold Kernel.occupation
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_sum, mul_sum, ← sum_add_distrib]
  simp_rw [fun i => R.mix h blend (R.finite_iterate hf i) n, R.fixed_iterate h hf]
  rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn).ne']

end FiniteMean.Reader
