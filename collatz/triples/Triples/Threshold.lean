module

public import Triples.Limits
import Mathlib.Tactic.Linarith

/-!
# The threshold exponent (Section 2)

The threshold is the first integer width attaining at least the
specified mean. We supply a default only for lengths with no such
width and prove eventual existence separately. The lower comparison
uses just the positive switch construction. The upper one uses the
wide-window conclusion.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Real Filter Topology
open scoped Classical

/-- A zero value when the defining set is empty has no bearing on the
limit. The first minimum is taken over starts, the second over widths. -/
def threshold (u : ℝ) (N : ℕ) : ℕ :=
  if h : ∃ K, u ≤ mean N K then Nat.find h else 0

/-- Admission is independent of width, so minimization preserves
the order across different widths. -/
theorem mean_mono (N : ℕ) : Monotone (mean N) := fun _ _ h =>
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (minimum_mono N h)) (Nat.cast_nonneg _)

theorem threshold_spec {u : ℝ} {N : ℕ} (h : ∃ K, u ≤ mean N K) (K : ℕ) :
    threshold u N ≤ K ↔ u ≤ mean N K := by
  rw [threshold,dite_eq_left h]
  exact ⟨fun le => (Nat.find_spec h).trans (mean_mono N le),Nat.find_min' h⟩

/-- Round up at an intermediate power to leave room for the integer
width. This proves eventual existence at the same time. -/
theorem threshold_above (table : EventualTable) {u b : ℝ} (hi : u < upperMean)
    (lt : 1/2 < b) :
    ∀ᶠ n : ℕ in atTop, (∃ K, u ≤ mean n K) ∧ (threshold u n : ℝ) < (n : ℝ)^b := by
  let δ := (b-1/2)/2
  have pos : 0 < δ := by unfold δ; linarith
  let K := fun n : ℕ => ⌈(n : ℝ)^(1/2+δ)⌉₊
  have high := wide_of_table table pos K (Eventually.of_forall fun _ => Nat.le_ceil _)
  obtain ⟨M,room⟩ := power_gap (by unfold δ; linarith : 1/2+δ < b) (by norm_num : (0 : ℝ) ≤ 2)
  filter_upwards [high.eventually (lt_mem_nhds hi),eventually_ge_atTop M,
    eventually_ge_atTop 1] with n hit big np
  have h : u ≤ mean n (K n) := le_of_lt hit
  have existsK : ∃ k, u ≤ mean n k := ⟨K n,h⟩
  refine ⟨existsK,lt_of_le_of_lt (Nat.cast_le.mpr ((threshold_spec existsK _).mpr h)) ?_⟩
  have one := Real.one_le_rpow (by exact_mod_cast np : (1 : ℝ) ≤ n)
    (by positivity : 0 ≤ 1/2+δ)
  have round : (K n : ℝ) < (n : ℝ)^(1/2+δ)+1 := Nat.ceil_lt_add_one (by positivity)
  linarith only [round,one,room n big]

/-- At every smaller positive exponent even the floor width fails to
force u. This comparison uses only attainability, not the cycle test. -/
theorem below_target {u a : ℝ} (lo : lowerMean < u) (pos : 0 < a) (lt : a < 1/2) :
    ∀ᶠ n : ℕ in atTop, mean n ⌊(n : ℝ)^a⌋₊ < u := by
  let δ := (u-lowerMean)/2
  have dp : 0 < δ := by unfold δ; linarith
  obtain ⟨M,size⟩ := power_large pos (by norm_num : (0 : ℝ) ≤ 24)
  obtain ⟨L,room⟩ := power_gap (by linarith : a*2 < 1) (by positivity : 0 ≤ 1/δ)
  obtain ⟨R,err⟩ := exists_nat_gt (9/δ)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop L,eventually_ge_atTop R,
    eventually_gt_atTop 0] with n m l r np
  let k := ⌊(n : ℝ)^a⌋₊
  have large : 24 ≤ k := Nat.le_floor (by norm_num; exact (size n m).le)
  obtain ⟨x,exc,_,bound⟩ := switch_lift n k np large
  have high : (k : ℝ)^2 ≤ (n : ℝ)^(a*2) := by
    rw [Real.rpow_mul (by positivity),Real.rpow_two]
    exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _
  have gap := room n l
  rw [Real.rpow_one,one_div,inv_mul_lt_iff₀ dp] at gap
  have e := (div_lt_iff₀ dp).mp (err.trans_le (Nat.cast_le.mpr r))
  have cmp : (minimum n k : ℝ) ≤ cost x k n := Nat.cast_le.mpr (minimum_le exc k)
  change mean n k < u
  rw [mean,div_lt_iff₀ (by positivity : 0 < (n : ℝ))]
  unfold δ at gap e
  linarith only [cmp,bound,high,gap,e]

/-- No limit for the ratio to the square root is asserted. -/
theorem exponent_of_table (table : EventualTable) {u : ℝ} (lo : lowerMean < u)
    (hi : u < upperMean) :
    (∀ᶠ n : ℕ in atTop, ∃ K, u ≤ mean n K) ∧
    Tendsto (fun n : ℕ => log (threshold u n)/log n) atTop (𝓝 (1/2 : ℝ)) := by
  have existsK := (threshold_above table hi (by norm_num : (1 : ℝ)/2 < 1)).mono
    (fun _ h => h.1)
  refine ⟨existsK,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    let d := max a (1/4)
    have pos : 0 < d := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have lt : d < 1/2 := max_lt ha (by norm_num)
    filter_upwards [existsK,below_target lo pos lt,eventually_gt_atTop 1] with n ex bad hn
    have np : 1 < (n : ℝ) := by exact_mod_cast hn
    have high : (n : ℝ)^d < threshold u n := by
      by_contra! h
      exact (not_le.mpr bad) ((threshold_spec ex _).mp (Nat.le_floor h))
    have step := log_lt_log (by positivity) high
    rw [Real.log_rpow (by positivity)] at step
    exact (le_max_left a (1/4)).trans_lt ((lt_div_iff₀ (log_pos np)).mpr step)
  · intro b hb
    filter_upwards [threshold_above table hi hb,below_target lo (by norm_num : (0 : ℝ) < 1/4)
      (by norm_num),eventually_gt_atTop 1] with n h bad hn
    have np : 1 < (n : ℝ) := by exact_mod_cast hn
    have tp : 0 < threshold u n := by
      by_contra! zero
      exact (not_le.mpr bad) ((threshold_spec h.1 _).mp (by omega))
    have step := log_lt_log (by positivity) h.2
    rw [Real.log_rpow (by positivity)] at step
    exact (div_lt_iff₀ (log_pos np)).mpr step

end Collatz.Triples
