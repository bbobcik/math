module

public import Collatz.StationaryWords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximizing residual entropy after charging for time

Maximize residual entropy minus the cost of time.
We allow a general residual function bounded by single-symbol entropy.
Affinity and upper semicontinuity of that function are explicit hypotheses.
All rates and prices are in natural units.
-/

@[expose] public section
noncomputable section
namespace StationaryWords
open Filter Topology Real Finset

/-- All finite-mean stationary laws, without a common moment bound. -/
def domain : Set Law := {p | ∃ A, Bounded A p}

/-- Contribution to the mean from a single gap. -/
def moment (p : Law) (i : ℕ) := p [i] * ((i : ℝ) + 1)

/-- Expected ticks per gap, including the mandatory tick at index zero. -/
def mean (p : Law) := ∑' i, moment p i

/-- Entropy of a single gap, which bounds the information rate even for dependent gaps. -/
def entropy (p : Law) := ∑' i, negMulLog (p [i])

variable {p : Law}

/-- Extract stationarity from membership in the optimization domain. -/
theorem stationary (hp : p ∈ domain) : Stationary p := by
  obtain ⟨_, h⟩ := hp
  exact h.1

/-- The one-gap probabilities exhaust the mass of the empty word. -/
theorem mass (hp : p ∈ domain) : HasSum (fun i => p [i]) 1 := by
  have h := stationary hp
  simpa only [h.1] using (h.2.2 []).1

/-- Each gap contributes a nonnegative amount to the expected clock. -/
theorem moment_nonneg (hp : p ∈ domain) (i : ℕ) : 0 ≤ moment p i :=
  mul_nonneg ((stationary hp).2.1 _).1 (by linarith [Nat.cast_nonneg (α := ℝ) i])

/-- The domain gives enough moment control to sum the clock contributions. -/
theorem moment_sum (hp : p ∈ domain) : HasSum (moment p) (mean p) := by
  have pos := moment_nonneg hp
  obtain ⟨A, h⟩ := hp
  exact (summable_of_sum_le pos h.2.2).hasSum

/-- Every gap takes at least one tick, so the mean is safe to use as a denominator. -/
theorem mean_ge (hp : p ∈ domain) : 1 ≤ mean p := by
  apply hasSum_le _ (mass hp) (moment_sum hp)
  intro i
  unfold moment
  nlinarith [mul_nonneg ((stationary hp).2.1 [i]).1 (Nat.cast_nonneg (α := ℝ) i)]

/-- Bound entropy at the actual mean, including the point mass at gap one. -/
theorem entropy_le (hp : p ∈ domain) : entropy p ≤ GapEntropy.geometric (mean p) := by
  have pos (i : ℕ) := ((stationary hp).2.1 [i]).1
  rcases (mean_ge hp).eq_or_lt with h | h
  · have hs := moment_sum hp
    rw [← h] at hs ⊢
    unfold entropy
    rw [(GapEntropy.mean_one pos (mass hp) hs).2]
    simp [GapEntropy.geometric]
  · exact (GapEntropy.mean_bound pos (mass hp) (moment_sum hp) h).2

/-- At every positive price d, entropy is bounded above by a constant
plus d times the mean. Later take d to be half the charged price. -/
theorem entropy_affine {d : ℝ} (hd : 0 < d) (hp : p ∈ domain) :
    entropy p ≤ 1 / (1 - exp (-d)) + d * mean p := by
  have excess : HasSum (fun i : ℕ => p [i] * i) (mean p - 1) := by
    simpa only [moment, mul_add, mul_one, add_sub_cancel_right] using (moment_sum hp).sub (mass hp)
  have h := (GapEntropy.geometricComparison (fun i => ((stationary hp).2.1 [i]).1)
    le_rfl (mass hp) excess (exp_pos (-d)) (exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)) one_pos).2
  rw [log_exp, log_one] at h
  unfold entropy
  linarith

/-- Every upper level set is confined to a common finite mean bound.
The price t has to be positive for this step. -/
theorem confine {c : Law → ℝ} (cap : ∀ x ∈ domain, c x ≤ entropy x)
    {t : ℝ} (ht : 0 < t) (u : ℝ) :
    ∃ A, ∀ x ∈ domain, u ≤ c x - t * mean x → Bounded A x := by
  have d : 0 < t / 2 := by linarith
  refine ⟨(1 / (1 - exp (-(t / 2))) - u) / (t / 2), ?_⟩
  intro x hx hu
  have H := stationary hx
  refine ⟨H, fun i => H.2.1 [i], ?_⟩
  intro s
  apply ((moment_sum hx).summable.sum_le_tsum s (fun i _ => moment_nonneg hx i)).trans
  apply (le_div_iff₀ d).mpr
  change mean x * _ ≤ _
  linarith [cap x hx, entropy_affine d hx]

/-- Cylinder convergence on each bounded-mean set is the relevant topology. -/
def Upper (c : Law → ℝ) : Prop :=
  ∀ (A : ℝ) (f : ℕ → Law) (x : Law), (∀ n, Bounded A (f n)) →
    Tendsto f atTop (𝓝 x) → ∀ r > c x, ∀ᶠ n in atTop, c (f n) ≤ r

/-- Closedness uses finite partial means before taking the limit.
Replacing the limiting mean by a presumed limit of means would be invalid. -/
theorem level_compact {c : Law → ℝ} (cap : ∀ x ∈ domain, c x ≤ entropy x)
    (upper : Upper c) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    IsCompact {x ∈ domain | u ≤ c x - t * mean x} := by
  obtain ⟨A, bound⟩ := confine cap ht u
  refine IsCompact.of_isClosed_subset (compact A) ?_ (fun x h => bound x h.1 h.2)
  apply IsSeqClosed.isClosed
  intro f x hf lim
  have h (n : ℕ) := bound (f n) (hf n).1 (hf n).2
  have hx : x ∈ domain := ⟨A, (compact A).isClosed.mem_of_tendsto lim (Eventually.of_forall h)⟩
  refine ⟨hx, ?_⟩
  suffices mean x ≤ (c x - u) / t by linarith [(le_div_iff₀ ht).mp this]
  apply (moment_sum hx).summable.tsum_le_of_sum_le
  intro s
  apply (le_div_iff₀ ht).mpr
  have partials : Tendsto (fun n => (∑ i ∈ s, moment (f n) i) * t) atTop
      (𝓝 ((∑ i ∈ s, moment x i) * t)) :=
    (tendsto_finsetSum s fun i _ => (tendsto_pi_nhds.mp lim [i]).mul_const _).mul_const _
  by_contra! high
  obtain ⟨r, hr, hr'⟩ := exists_between high
  obtain ⟨n, lo, hi⟩ := ((partials.eventually_const_lt hr').and
    (upper A f x h lim (r + u) (by linarith))).exists
  have hn := (hf n).1
  have small : (∑ i ∈ s, moment (f n) i) ≤ mean (f n) :=
    (moment_sum hn).summable.sum_le_tsum s (fun i _ => moment_nonneg hn i)
  linarith [(hf n).2, mul_le_mul_of_nonneg_right small ht.le]

/-- The constant gap-one process witnesses nonemptiness. Its only words
of positive probability consist entirely of zeros in our encoding. -/
theorem inhabited_domain : domain.Nonempty := by
  -- The deterministic word of zeros has one tick per gap and witnesses nonemptiness.
  let p : Law := fun w => if w.sum = 0 then 1 else 0
  have prob (w : List ℕ) : 0 ≤ p w ∧ p w ≤ 1 := by unfold p; split <;> simp
  have mom : HasSum (moment p) 1 := by
    convert hasSum_ite_eq (0 : ℕ) (1 : ℝ) using 1
    funext i
    by_cases h : i = 0 <;> simp [moment, p, h]
  refine ⟨p, 1, ⟨by simp [p], prob, ?_⟩, fun i => prob [i], ?_⟩
  · intro w
    constructor
    · convert hasSum_ite_eq (0 : ℕ) (p w) using 1
      funext i
      by_cases h : i = 0 <;> simp [p, h]
    · convert hasSum_ite_eq (0 : ℕ) (p w) using 1
      funext i
      by_cases h : i = 0 <;> simp [p, h]
  · intro s
    apply le_trans _ mom.tsum_eq.le
    exact mom.summable.sum_le_tsum s (fun i _ =>
      mul_nonneg (prob [i]).1 (by linarith [Nat.cast_nonneg (α := ℝ) i]))

/-- Affinity only requires mixtures with both weights strictly positive. -/
def AffineOnLaws (c : Law → ℝ) : Prop :=
  ∀ x ∈ domain, ∀ y ∈ domain, ∀ z ∈ domain, ∀ t : ℝ, 0 < t → t < 1 →
    (∀ w, x w = t * y w + (1 - t) * z w) → c x = t * c y + (1 - t) * c z

/-- Mixing admissible laws mixes their expected tick costs with the same weights. -/
theorem affine_mean : AffineOnLaws mean := by
  intro x hx y hy z hz t _ _ mix
  apply (moment_sum hx).unique
  convert ((moment_sum hy).mul_left t).add ((moment_sum hz).mul_left (1 - t)) using 1
  funext i
  unfold moment
  rw [mix]
  ring

/-- The same optimizer compares against every finite-mean stationary law,
even if the competing law is a mixture. -/
theorem optimizer {c : Law → ℝ} (cap : ∀ x ∈ domain, c x ≤ entropy x)
    (upper : Upper c) (aff : AffineOnLaws c) {t : ℝ} (ht : 0 < t) :
    ∃ x ∈ domain, IsMaxOn (fun p => c p - t * mean p) domain x ∧ Extreme domain x := by
  apply select inhabited_domain _ (level_compact cap upper ht)
  intro x hx y hy z hz r hr hr' mix
  rw [aff x hx y hy z hz r hr hr' mix, affine_mean x hx y hy z hz r hr hr' mix]
  ring

end StationaryWords
