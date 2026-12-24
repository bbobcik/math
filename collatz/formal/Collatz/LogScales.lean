module

public import Collatz.ScaleGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Averaging over logarithmic scales

Discrete averaging on logarithmic scales. A unit increase of f
at i contributes to f(bt)-f(at) precisely for at ≤ i < bt. The total
logarithmic weight of those scales is bounded by log(b/a) plus the
rounding cost 1/T at starting scale T.
-/

@[expose] public section
noncomputable section
namespace LogScales
open Real Finset

/-- Width of the interval from t to t+1 in logarithmic coordinates. -/
def weight (t : ℕ) := log (↑(t + 1 : ℕ)) - log (t : ℝ)

/-- For positive indices the scale weights preserve the direction of inequalities. -/
theorem weight_pos {t : ℕ} (ht : 0 < t) : 0 ≤ weight t :=
  sub_nonneg.mpr (log_le_log (Nat.cast_pos.mpr ht) (Nat.cast_le.mpr (Nat.le_succ t)))

variable {a b T N : ℕ}

/-- One additional integer past the endpoint costs at most 1/T. -/
theorem round_log (ha : 0 < a) (ab : a ≤ b) (ht : 0 < T)
    {l u : ℕ} (hl : T ≤ l) (hu : l ≤ u) (fit : a * u ≤ b * l + a) :
    log (u : ℝ) - log (l : ℝ) ≤ -log ((a : ℝ) / b) + 1 / T := by
  have A : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have B : (0 : ℝ) < b := Nat.cast_pos.mpr (ha.trans_le ab)
  have L : (0 : ℝ) < l := Nat.cast_pos.mpr (ht.trans_le hl)
  have U : (0 : ℝ) < u := Nat.cast_pos.mpr ((ht.trans_le hl).trans_le hu)
  have P : (0 : ℝ) < T := Nat.cast_pos.mpr ht
  have h : (a : ℝ) * u ≤ b * l + (a : ℝ) := by exact_mod_cast fit
  have t := log_le_sub_one_of_pos (show 0 < ((a : ℝ) * u) / (b * l) by positivity)
  have bound : ((a : ℝ) * u) / (b * l) ≤ 1 + 1 / T := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply h.trans
    have le : (a : ℝ) * T ≤ b * l := by exact_mod_cast Nat.mul_le_mul ab hl
    field_simp
    linarith
  rw [log_div (by positivity) (by positivity), log_mul A.ne' U.ne',
    log_mul B.ne' L.ne'] at t
  rw [log_div A.ne' B.ne']
  linarith

/-- Count all scales whose dilated interval covers one fixed index. -/
theorem coverage (ha : 0 < a) (ab : a ≤ b) (ht : 0 < T) (N i : ℕ) :
    ∑ t ∈ Ico T N, (if a * t ≤ i ∧ i < b * t then weight t else 0) ≤
      -log ((a : ℝ) / b) + 1 / T := by
  let l := max T (i / b + 1)
  let u := max l (i / a + 1)
  have hl : T ≤ l := le_max_left _ _
  have hu : l ≤ u := le_max_left _ _
  have hb := ha.trans_le ab
  have sub : (Ico T N).filter (fun t => a * t ≤ i ∧ i < b * t) ⊆ Ico l u := by
    intro t h
    obtain ⟨mem, x, y⟩ := mem_filter.mp h
    rw [Nat.mul_comm] at x y
    exact mem_Ico.mpr ⟨max_le (mem_Ico.mp mem).1 ((Nat.div_lt_iff_lt_mul hb).mpr y),
      lt_of_lt_of_le (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ha).mpr x)) (le_max_right _ _)⟩
  have fit : a * u ≤ b * l + a := by
    rcases le_total l (i / a + 1) with h | h
    · have low : i < b * l := by
        rw [Nat.mul_comm]
        exact (Nat.div_lt_iff_lt_mul hb).mp (show i / b + 1 ≤ l from le_max_right _ _)
      unfold u
      rw [max_eq_right h, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_right ((Nat.mul_div_le i a).trans low.le) _
    unfold u
    rw [max_eq_left h]
    exact (Nat.mul_le_mul_right _ ab).trans (Nat.le_add_right _ _)
  rw [← sum_filter]
  apply (sum_le_sum_of_subset_of_nonneg sub (fun t ht' _ =>
    weight_pos ((ht.trans_le hl).trans_le (mem_Ico.mp ht').1))).trans
  unfold weight
  rw [sum_Ico_sub (fun n => log (n : ℝ)) hu]
  exact round_log ha ab ht hl hu fit

/-- Exchange the two finite sums to charge each increment only for
the scales which contain it. A common endpoint U can cover many ratios. -/
theorem average {f : ℕ → ℝ} (pos : 0 ≤ f 0) (mono : Monotone f)
    (ha : 0 < a) (ab : a ≤ b) (ht : 0 < T) {U : ℕ} (fit : b * N ≤ U) :
    ∑ t ∈ Ico T N, weight t * (f (b * t) - f (a * t)) ≤
      (-log ((a : ℝ) / b) + 1 / T) * f U := by
  -- Count how often each nonnegative increment appears across the scales.
  let d (i : ℕ) := f (i + 1) - f i
  have hd (i : ℕ) : 0 ≤ d i := sub_nonneg.mpr (mono (Nat.le_succ i))
  have eq (t : ℕ) (h : t ∈ Ico T N) :
      weight t * (f (b * t) - f (a * t)) =
      ∑ i ∈ range U, (if a * t ≤ i ∧ i < b * t then weight t else 0) * d i := by
    have le := (Nat.mul_le_mul_left b (mem_Ico.mp h).2.le).trans fit
    have set : (range U).filter (fun i => a * t ≤ i ∧ i < b * t) = Ico (a * t) (b * t) := by
      ext i
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    simp only [ite_mul, zero_mul, ← sum_filter, set, ← mul_sum, d]
    rw [sum_Ico_sub f (Nat.mul_le_mul_right _ ab)]
  rw [sum_congr rfl eq, sum_comm]
  simp only [← sum_mul]
  apply le_trans (sum_le_sum (s := range U) fun i _ =>
    mul_le_mul_of_nonneg_right (coverage ha ab ht N i) (hd i))
  unfold d
  rw [← mul_sum, sum_range_sub f]
  have low := log_nonpos (div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg (α := ℝ) b))
    ((div_le_one (Nat.cast_pos.mpr (ha.trans_le ab))).mpr (Nat.cast_le.mpr ab))
  exact mul_le_mul_of_nonneg_left (sub_le_self _ pos)
    (add_nonneg (neg_nonneg.mpr low) (by positivity))

end LogScales
