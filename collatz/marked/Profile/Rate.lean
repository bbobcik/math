import Marked

/-!
# Uniform errors of the form exp(−c log²(2+k))

The proof will take a sum over trits, move a cut a bounded number of
ticks, and sum over future depths. These operations can change the two
absolute constants. They must never introduce dependence on the root,
the depth, or the choice of a statistical test.

We include depth zero throughout. The shift by 2 allows us to square
logarithmic inequalities without checking a sign at every use.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open Real Filter MathFind.Bridge
open scoped Topology

/-- Error at depth k. A *smaller* positive c permits a larger error. -/
def rate (c : ℝ) (k : ℕ) : ℝ := exp (-c * (log (2 + (k:ℝ)))^2)

/-- Positivity also covers the first two levels, where the bound can be large. -/
theorem rate_pos (c : ℝ) (k : ℕ) : 0 < rate c k := exp_pos _

/-- Past a cut k we may use the error at the cut for every later term. -/
theorem rate_mono {c : ℝ} (hc : 0 < c) {k l : ℕ} (h : k ≤ l) :
    rate c l ≤ rate c k := by
  have h₁ := log_le_log (by positivity : 0 < 2+(k:ℝ))
    (show 2 + (k:ℝ) ≤ 2 + l by gcongr)
  have h₂ : 0 ≤ log (2 + (k:ℝ)) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by nlinarith) (by linarith))

/-- Absorb any fixed polynomial factor by spending half the exponent.
The maximum cost of the linear term in the logarithm follows by
completing a square. We will need this even for a signed first moment. -/
theorem rate_weight {c : ℝ} (hc : 0 < c) (m k : ℕ) :
    (2 + (k:ℝ))^m * rate c k ≤ exp ((m:ℝ)^2 / (2*c)) * rate (c/2) k := by
  have he := exp_nat_mul (log (2+(k:ℝ))) m
  rw [exp_log (by positivity)] at he
  unfold rate
  rw [← he, ← exp_add, ← exp_add, exp_le_exp]
  -- Reserve half of the decay for the final estimate. Completing the square in
  -- log(2+k) pays for an arbitrary fixed polynomial weight.
  have h : (m:ℝ)*log (2+k) - c/2 * (log (2+k))^2 ≤ (m:ℝ)^2 / (2*c) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg ((m:ℝ) - c * log (2+k))]
  linarith only [h]

/-- A prefix of at most d ticks can shift the time in the error estimate.
The constant depends only on the fixed d and c, even if k is small. -/
theorem rate_shift {c : ℝ} (hc : 0 < c) (d k r : ℕ) (hr : r ≤ d) :
    rate c k ≤ exp (c * log (2+(d:ℝ))^2) * rate (c/2) (r+k) := by
  have hh : 2 + ((r+k:ℕ):ℝ) ≤ (2 + (d:ℝ)) * (2 + k) := by
    push_cast
    nlinarith [Nat.cast_le (α:=ℝ) |>.mpr hr, Nat.cast_nonneg (α:=ℝ) k,
      Nat.cast_nonneg (α:=ℝ) d]
  have hl := log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by positivity)] at hl
  have hn := log_nonneg (show 1 ≤ 2 + ((r+k:ℕ):ℝ) by
    linarith [Nat.cast_nonneg (α:=ℝ) (r+k)])
  have h : log (2+((r+k:ℕ):ℝ))^2 ≤ 2*(log (2+(d:ℝ))^2 + log (2+(k:ℝ))^2) := by
    nlinarith [sq_nonneg (log (2+(d:ℝ))-log (2+(k:ℝ)))]
  unfold rate
  rw [← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h hc.le]

/-- The upstream summable weight is (1+k)⁻⁴. Comparing with it keeps the
argument independent of any asymptotic notation or threshold convention. -/
theorem rate_sum {c : ℝ} (hc : 0 < c) : Summable (rate c) := by
  refine Summable.of_nonneg_of_le (fun k => (rate_pos c k).le) ?_
    (token_summable.mul_left (exp (4/c)))
  intro k
  have hl := log_le_log (by positivity : 0 < 1+(k:ℝ))
    (show 1+(k:ℝ) ≤ 2+k by linarith)
  have hs : 4*log (2+(k:ℝ)) - c*(log (2+k))^2 ≤ 4/c := by
    rw [le_div_iff₀ hc]
    nlinarith only [sq_nonneg (c * log (2+(k:ℝ)) - 2)]
  unfold rate token Ternary.Cover.logGap
  rw [← exp_add, exp_le_exp]
  linarith only [hl, hs]

/-- In particular, the bound is a genuine error tending to zero. -/
theorem rate_zero {c : ℝ} (hc : 0 < c) : Tendsto (rate c) atTop (𝓝 0) :=
  (rate_sum hc).tendsto_atTop_zero

/-- Separate the distance from the cut from the location of the cut.
The first factor will survive the sum over all future increments. -/
theorem rate_split {c : ℝ} (hc : 0 < c) (k i : ℕ) :
    rate c (k+i) ≤ rate (c/2) k * rate (c/2) i := by
  -- One half of the exponent pays for the starting index k. The other gives a
  -- summable majorant in the displacement i.
  have he : rate c (k+i) = rate (c/2) (k+i) * rate (c/2) (k+i) := by
    unfold rate
    rw [← exp_add]
    congr 1
    ring
  rw [he]
  exact mul_le_mul (rate_mono (by positivity) (by omega))
    (rate_mono (by positivity) (by omega)) (rate_pos _ _).le (rate_pos _ _).le

/-- One bound on consecutive differences gives a common rate of convergence
for an entire family of real sequences. In applications the index is a
signed integer root. No finiteness or compactness of the family is assumed. -/
theorem limit_of_steps {α : Type*} (F : ℕ → α → ℝ) {C c : ℝ}
    (hC : 0 < C) (hc : 0 < c)
    (step : ∀ k x, |F (k+1) x - F k x| ≤ C * rate c k) :
    ∃ f : α → ℝ, ∃ B : ℝ, 0 < B ∧ (∀ x, Tendsto (fun k => F k x) atTop (𝓝 (f x))) ∧
      ∀ k x, |F k x - f x| ≤ B * rate (c/2) k := by
  let d := fun k => C * rate c k
  have hd : Summable d := (rate_sum hc).mul_left _
  have bound (x : α) (k : ℕ) : dist (F k x) (F k.succ x) ≤ d k := by
    rw [dist_comm, Real.dist_eq]
    exact step k x
  -- Pick the pointwise limits first. The same summable sequence d
  -- dominates the variation at every x, so the tail bound is uniform.
  have conv (x : α) : ∃ a, Tendsto (fun k => F k x) atTop (𝓝 a) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
      (Summable.of_nonneg_of_le (fun _ => dist_nonneg) (bound x) hd))
  choose f hf using conv
  have hh := rate_sum (show 0 < c/2 by positivity)
  have hp := hh.tsum_pos (fun i => (rate_pos _ i).le) 0 (rate_pos _ _)
  refine ⟨f, C * ∑' i, rate (c/2) i, by positivity, hf, ?_⟩
  intro k x
  rw [← Real.dist_eq]
  refine (dist_le_tsum_of_dist_le_of_tendsto d (bound x) hd (hf x) k).trans ?_
  have hs : Summable (fun i => d (k+i)) := by
    simpa only [add_comm k] using (summable_nat_add_iff k).mpr hd
  calc
    _ ≤ ∑' i, C * (rate (c/2) k * rate (c/2) i) :=
      hs.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (rate_split hc k i) hC.le)
        ((hh.mul_left _).mul_left _)
    _ = _ := by rw [tsum_mul_left, tsum_mul_left]; ring

end Collatz.Profile
