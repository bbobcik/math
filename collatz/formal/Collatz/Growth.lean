module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform exponential rates from finite estimates

Uniform exponential growth for families of counts. The parameter α may
be infinite. In every estimate the threshold is independent of the parameter.
We use exponentials for estimates so that empty summands cause no log of zero.
-/

@[expose] public section
namespace Growth
open Filter Real

variable {α : Type*}

/-- Uniform log rate t, measured per tick. The two inequalities also
enforce positivity at every sufficiently large depth. -/
def Rate (f : ℕ → α → ℕ) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ z,
    exp ((t - ε) * k) ≤ (f k z : ℝ) ∧ (f k z : ℝ) ≤ exp ((t + ε) * k)

/-- The familiar absolute-error formulation for positive counts. -/
theorem rate_iff {f : ℕ → α → ℕ} (pos : ∀ k z, 0 < f k z) (t : ℝ) :
    Rate f t ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ z,
      |log (f k z) / k - t| ≤ ε := by
  have point (k : ℕ) (hk : 0 < k) (z : α) (ε : ℝ) :
      (exp ((t - ε) * k) ≤ (f k z : ℝ) ∧ (f k z : ℝ) ≤ exp ((t + ε) * k)) ↔
      |log (f k z) / k - t| ≤ ε := by
    have hp : (0 : ℝ) < f k z := by exact_mod_cast pos k z
    have h : (0 : ℝ) < k := by exact_mod_cast hk
    rw [← le_log_iff_exp_le hp, ← log_le_iff_le_exp hp, abs_le,
        ← le_div_iff₀ h, ← div_le_iff₀ h]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  constructor <;> intro H ε he <;>
    filter_upwards [H ε he, eventually_gt_atTop 0] with k h hk z
  · exact (point k hk z ε).mp (h z)
  · exact (point k hk z ε).mpr (h z)

/-- A sum of k+1 terms costs arbitrarily little in exponential rate.
Square the tangent-line estimate for exp to dominate a linear factor. -/
theorem linearCost {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (k : ℝ) + 1 ≤ exp (ε * k) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / ε ^ 2)
  filter_upwards [eventually_ge_atTop K] with k hk
  have h : 4 < k * ε ^ 2 := (div_lt_iff₀ (pow_pos he 2)).mp
    (hK.trans_le (by exact_mod_cast hk))
  have kn : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hx := mul_nonneg he.le kn
  rw [show ε * k = ε * k / 2 + ε * k / 2 by ring, exp_add]
  apply le_trans _ (mul_self_le_mul_self (by linarith) (add_one_le_exp (ε * k / 2)))
  nlinarith [mul_le_mul_of_nonneg_right h.le kn]

/-- C k m z counts histories with m events and budget k. Extra budget
can pay for extra events at a guaranteed price of p ticks each. -/
def Extendible (C : ℕ → ℕ → α → ℕ) (p : ℕ) : Prop :=
  ∀ k m l r : ℕ, k + p * r ≤ l → ∀ z, C k m z ≤ C l (m + r) z

/-- Only fixed integer ratios b/j are required. The allowance of one
per scale n is independent of b, so its cost per tick vanishes as b grows. -/
def RayUpper (C : ℕ → ℕ → α → ℕ) (t : ℝ) : Prop :=
  ∀ b j : ℕ, 0 < j → j ≤ b → ∀ᶠ n : ℕ in atTop, ∀ z,
    (C (b * n) (j * n) z : ℝ) ≤ exp ((t * b + 1) * n)

/-- One fixed ratio suffices for the lower bound. -/
def RayLower (C : ℕ → ℕ → α → ℕ) (t : ℝ) (q : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ z,
    exp ((t - ε) * (q : ℝ) * n) ≤ (C (q * n) n z : ℝ)

variable {C : ℕ → ℕ → α → ℕ} {t : ℝ} {p q : ℕ}

/-- Round m to the next multiple of n. A single block absorbs the time
remainder and p blocks cover the extra events. -/
theorem roundBlock (ext : Extendible C p) {k m N n : ℕ} (hm : m ≤ k)
    (hn : 0 < n) (hk : k < (N + 1) * n) :
    ∃ j ∈ Finset.Icc 1 (N + 1 + p), ∀ z, C k m z ≤ C ((N + 1 + p) * n) (j * n) z := by
  let j := m / n + 1
  have hj : j ≤ N + 1 := Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hn).mpr (hm.trans_lt hk))
  have h₁ : m < j * n := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ m hn
  have h₂ : j * n ≤ m + n := by
    rw [show j = m / n + 1 from rfl, Nat.add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self m n) n
  refine ⟨j, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, by omega⟩, ?_⟩
  have cost : k + p * (j * n - m) ≤ (N + 1 + p) * n := by
    rw [Nat.add_mul (N + 1) p]
    exact Nat.add_le_add hk.le (Nat.mul_le_mul_left p (by omega))
  simpa [Nat.add_sub_of_le h₁.le] using ext k m _ (j * n - m) cost

/-- The finite grid makes all thresholds simultaneous. No convergence
uniform in the choice of ratio is assumed. -/
theorem uniformUpper (ext : Extendible C p) (ht : 0 ≤ t) (upper : RayUpper C t)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ m ≤ k, ∀ z, (C k m z : ℝ) ≤ exp ((t + ε) * k) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((t * (1 + p) + 1) / ε)
  have slack := (div_lt_iff₀ he).mp hN
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero] at slack
    nlinarith
  let b := N + 1 + p
  have grid : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.Icc 1 b, ∀ z,
      (C (b * n) (j * n) z : ℝ) ≤ exp ((t * b + 1) * n) := by
    apply (Finset.eventually_all _).mpr
    intro j hj
    exact upper b j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
  obtain ⟨M, hM⟩ := eventually_atTop.mp grid
  filter_upwards [eventually_ge_atTop (N * (M + N))] with k hk m hm z
  let n := k / N
  have big : M + N ≤ n := (Nat.le_div_iff_mul_le hn).mpr (by rwa [Nat.mul_comm])
  have fit : k < (N + 1) * n := by
    have h : k < N * (n + 1) := Nat.lt_mul_div_succ k hn
    rw [Nat.mul_succ] at h
    rw [Nat.succ_mul]
    omega
  -- Round the requested count up to a grid point without exceeding the padded budget.
  obtain ⟨j, hj, h⟩ := roundBlock ext hm (by omega : 0 < n) fit
  apply le_trans (Nat.cast_le.mpr (h z))
  apply (hM n (by omega) j hj z).trans
  apply exp_le_exp.mpr
  have a : t * b + 1 ≤ (t + ε) * N := by unfold b; push_cast; linarith
  have d : (N : ℝ) * n ≤ k := by exact_mod_cast Nat.mul_div_le k N
  exact (mul_le_mul_of_nonneg_right a (Nat.cast_nonneg n)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left d (by linarith))

/-- The total count at depth k sums all possible event counts. -/
def total (C : ℕ → ℕ → α → ℕ) (k : ℕ) (z : α) :=
  ∑ m ∈ Finset.range (k + 1), C k m z

/-- Dropping the remainder of division by q loses at most t*q in
the exponent, absorbed by half the requested tolerance. -/
theorem roundTime (ht : 0 ≤ t) (hq : 0 < q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (t - ε) * k ≤ (t - ε / 2) * (q : ℝ) * (↑(k / q : ℕ) : ℝ) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (t * q / (ε / 2))
  filter_upwards [eventually_ge_atTop K] with k hk'
  let n := k / q
  have fit : q * n ≤ k := Nat.mul_div_le k q
  have a : (q : ℝ) * n ≤ k := by exact_mod_cast fit
  have b : (k : ℝ) < q * ((n : ℝ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ k hq
  have c := (div_lt_iff₀ (by linarith : 0 < ε / 2)).mp
    (hK.trans_le (by exact_mod_cast hk' : (K : ℝ) ≤ k))
  nlinarith [mul_le_mul_of_nonneg_left b.le ht, mul_le_mul_of_nonneg_left a he.le]

/-- If one block of length r can be repeated with factor B and the
remainder can be filled freely, the rate log B / r is achievable up
to arbitrarily small losses. The threshold is uniform over all starts. -/
theorem repeatedLower {α : Type*} {f : ℕ → α → ℕ} {r B : ℕ} {t ε : ℝ}
    (hr : 0 < r) (ht : 0 ≤ t) (he : 0 < ε)
    (block : exp ((t - ε / 2) * r) ≤ (B : ℝ))
    (repeatable : ∀ n z, B ^ (n / r) ≤ f n z) :
    ∀ᶠ n : ℕ in atTop, ∀ z, exp ((t - ε) * n) ≤ (f n z : ℝ) := by
  filter_upwards [roundTime ht hr he] with n hn z
  apply le_trans _ (Nat.cast_le.mpr (repeatable n z))
  rw [Nat.cast_pow]
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le block (n / r))
  rw [← exp_natCast_mul, exp_le_exp, mul_comm ((n / r : ℕ) : ℝ)]
  exact hn

/-- Round time down to q times an integer. The omitted ticks cost at
most t*q in the exponent, absorbed by half the requested tolerance. -/
theorem uniformLower (ext : Extendible C p) (ht : 0 ≤ t) (hq : 0 < q)
    (lower : RayLower C t q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ z, exp ((t - ε) * k) ≤ (total C k z : ℝ) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (lower (ε / 2) (by linarith))
  filter_upwards [eventually_ge_atTop (M * q), roundTime ht hq he] with k hk hk' z
  let n := k / q
  have fit : q * n ≤ k := Nat.mul_div_le k q
  -- Spend the remainder on extra time only, keeping the event count fixed.
  have more := ext (q * n) n k 0 (by simpa using fit) z
  have part : C k n z ≤ total C k z :=
    Finset.single_le_sum (f := fun m => C k m z) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self k q)))
  apply le_trans _ (Nat.cast_le.mpr (more.trans part))
  apply le_trans _ (hM n ((Nat.le_div_iff_mul_le hq).mpr hk) z)
  apply exp_le_exp.mpr
  exact hk'

/-- The upper bound spends half the error on rounding and half on
summing over the possible numbers of gaps. -/
theorem totalUpper (ext : Extendible C p) (ht : 0 ≤ t) (upper : RayUpper C t)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ z, (total C k z : ℝ) ≤ exp ((t + ε) * k) := by
  have hh : 0 < ε / 2 := by linarith
  filter_upwards [uniformUpper ext ht upper hh, linearCost hh] with k hi cost z
  unfold total
  rw [Nat.cast_sum]
  have h := Finset.sum_le_card_nsmul (Finset.range (k + 1)) (fun m => (C k m z : ℝ))
    (exp ((t + ε / 2) * k)) (fun m hm => hi m (Nat.le_of_lt_succ (Finset.mem_range.mp hm)) z)
  rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
  apply h.trans
  apply (mul_le_mul_of_nonneg_right cost (exp_pos _).le).trans
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith)

/-- Transfer fixed-ratio estimates to the total at every large depth. -/
theorem rate_of_rays (ext : Extendible C p) (ht : 0 ≤ t) (hq : 0 < q)
    (upper : RayUpper C t) (lower : RayLower C t q) : Rate (total C) t := by
  intro ε he
  filter_upwards [uniformLower ext ht hq lower he, totalUpper ext ht upper he] with k lo hi z
  exact ⟨lo z, hi z⟩

end Growth
