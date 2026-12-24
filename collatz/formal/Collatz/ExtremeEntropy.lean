module

public import Collatz.HighBounds
public import Collatz.FiniteTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The entropy dichotomy for extreme stationary laws

The stationary entropy implication needed for Conjecture C.
At a deficient trit rate, any positive residual rate would force
more information in a long translation than the sliding estimate
allows. No infinite process or infinite conditioning field is used.
-/

@[expose] public section
noncomputable section
namespace StationaryWords
open TritStream High Real Filter Topology
variable {p : Law}

/-- Normalize the number of complete starts by the prefix length. -/
theorem starts_limit (C K : ℕ) (hc : 0 < C) :
    Tendsto (fun m : ℕ => (↑(C * m - K : ℕ) : ℝ) / m) atTop (𝓝 (C : ℝ)) := by
  have t : Tendsto (fun m : ℕ => (K : ℝ) / m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have l := t.const_sub (C : ℝ)
  rw [sub_zero] at l
  apply l.congr'
  filter_upwards [eventually_ge_atTop K, eventually_gt_atTop 0] with m h hm
  rw [Nat.cast_sub (h.trans (Nat.le_mul_of_pos_left _ hc)), Nat.cast_mul, sub_div,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hm.ne')]

/-- At fixed precision ratio C, a deficient rate permits an arbitrarily
small upper bound per added trit. The constants depending on the window
width multiply terms tending to zero. -/
theorem deficient_bound (hp : p ∈ domain) (ext : Extreme domain p)
    (deficit : tritRate p < log 3) {C : ℕ} (big : mean p < C)
    {ε : ℝ} (he : 0 < ε) : rate residual p ≤ ε * C := by
  have hc : 0 < C := Nat.cast_pos.mp (lt_trans (zero_lt_one.trans_le (mean_ge hp)) big)
  -- Fix the width and both coefficients before sending the word length to infinity.
  obtain ⟨K, _, M, L, hm, hl, slide⟩ := sliding_activity hp ext deficit he
  have tr : Tendsto (fun n : ℕ => trits p n / n) atTop (𝓝 (tritRate p)) := trit_limit hp
  have err := extra_limit hp hc
  have tail : Tendsto (fun m : ℕ => tailCost p C m / m) atTop (𝓝 0) :=
    entropy_tail hp ext big
  have backup := tail.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have clk := clock_limit hp
  -- Normalize the endpoint costs separately so the auxiliary terms vanish.
  have low := (((blocks.limit hp).sub err).sub backup).sub clk
  have pay := ((defect_limit tr hc).add clk).add ((err.add backup).const_mul 2)
  have last : Tendsto (fun m : ℕ => (3 * (K : ℝ)) / m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have up := (((starts_limit C K hc).const_mul (ε - L * tritRate p)).add
    ((pay.const_mul M).add ((linear_limit tr hc).const_mul L))).add last
  simp only [add_zero, sub_zero, mul_zero, zero_add] at low up
  rw [show (ε - L * tritRate p) * C + L * (C * tritRate p) = ε * C by ring] at up
  apply le_of_tendsto_of_tendsto low up
  filter_upwards [eventually_ge_atTop K] with m h
  have fit := h.trans (Nat.le_mul_of_pos_left m hc)
  -- At this length every complete window fits inside the chosen suffix.
  have bound := slide (paired hp m (C * m)) data scaled shift (C * m) fit (shifted hp m (C * m) · K)
  obtain ⟨a, b⟩ := endpoints hp m (C * m) (a := (C : ℝ)) (by rw [Nat.cast_mul])
  have t := a.trans (bound.trans (add_le_add_left (add_le_add_right
    (add_le_add (mul_le_mul_of_nonneg_left b hm.le)
      (mul_le_mul_of_nonneg_left (output_bound hp m (C * m)) hl.le)) _) _))
  have normalized := div_le_div_of_nonneg_right t (Nat.cast_nonneg (α := ℝ) m)
  simpa only [add_div, sub_div, mul_div_assoc] using normalized

/-- A positive conditional rate forces at least log 3 nats of output
entropy per gap. This is the direction required by the upper bound. -/
theorem full_trits (hp : p ∈ domain) (ext : Extreme domain p)
    (positive : 0 < rate residual p) : log 3 ≤ tritRate p := by
  by_contra! h
  -- Choose the time cutoff above the mean so that the discarded tail costs o(m).
  obtain ⟨C, big⟩ := exists_nat_gt (mean p)
  have pos := (zero_lt_one.trans_le (mean_ge hp)).trans big
  have t := deficient_bound hp ext h big (div_pos (half_pos positive) pos)
  rw [div_mul_cancel₀ _ pos.ne'] at t
  linarith

/-- Joint entropy per gap is bounded by the entropy of one gap. -/
theorem joint_cap (hp : p ∈ domain) : rate Word.joint p ≤ entropy p := by
  have t := increment_rate hp 0 1
  have one : Word.joint p 1 = entropy p := by
    have ok : Summable (fun w : ℕ × Unit => negMulLog (p [w.1])) := Word.summable_entropy hp 1
    change (∑' w : ℕ × Unit, negMulLog (p [w.1])) = entropy p
    rw [ok.tsum_prod]
    simp [entropy]
  have zero : 0 ≤ Word.joint p 0 := (residual_nonneg p hp 0).trans (residual_le p hp 0)
  rw [Nat.add_zero, one, Nat.cast_one, one_mul] at t
  linarith

end StationaryWords

namespace Collatz.InverseTree
open StationaryWords Real

/-- The stationary law inequality for the actual ternary observations. -/
theorem extremeBound : ExtremeBound (rate residual) := by
  intro p hp ext
  by_cases positive : 0 < rate residual p
  · have h := full_trits hp ext positive
    unfold tritRate at h
    exact le_max_of_le_right (by linarith [joint_cap hp])
  exact le_max_of_le_left (le_of_not_gt positive)

/-- Uniform fixed-ratio upper bound on the number of gap lists. -/
theorem maximumBound : MaximumBound :=
  maximum_of_variational (variational_of_stationary blocks.cap blocks.upper blocks.affine
    (retains_of_finite blocks finiteTransfer) extremeBound)

open Filter in
/-- Uniform upper half of Conjecture C at every sufficiently large
depth, including repeated visits to a label at different depths. -/
theorem leavesUpper (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ z : Root,
      (leaves k z.val : ℝ) ≤ exp ((log (4 / 3) + ε) * k) := by
  filter_upwards [Growth.totalUpper extendible (log_nonneg (by norm_num : (1 : ℝ) ≤ 4 / 3))
    (upper maximumBound) he] with k hi z
  rw [depth]
  exact hi z

/-- The upper half is discharged. The uniform lower blocks at mean
four are the sole remaining argument. -/
theorem conjectureC_of_lower (lo : LowerBlocks) : ConjectureC :=
  conjectureC_of_bounds maximumBound (minimum_of_blocks lo)

end Collatz.InverseTree
