module

public import Collatz.FiniteEntropy
import Mathlib.Tactic.Linarith

/-!
# Entropy after a finite observation

Forgetting information in a countable experiment with a finite
observation. The observation can be any deterministic label, including
the trits of an affine numerator. No independence is assumed.
-/

@[expose] public section
noncomputable section
namespace ObservedEntropy
open Real Filter Topology Finset

variable {X Y : Type*} [DecidableEq Y] (tag : X → Y) {p : X → ℝ}

/-- The output distribution. -/
def dist (p : X → ℝ) (y : Y) := ∑' x, if tag x = y then p x else 0

/-- Write the mass of one label as a sum over all points with a matching indicator. -/
theorem fiber (hp : Summable p) (y : Y) :
    HasSum (fun x => if tag x = y then p x else 0) (dist tag p y) :=
  by
    have h : Summable (fun x => if tag x = y then p x else 0) := by
      apply (hp.indicator {x | tag x = y}).congr
      intro x
      by_cases h : tag x = y <;> simp [Set.indicator, h]
    exact h.hasSum

/-- A fiber contains the sampled point itself, so grouping can only increase its mass. -/
theorem dominates (hp : Summable p) (pos : ∀ i, 0 ≤ p i) (x : X) :
    p x ≤ dist tag p (tag x) := by
  have le := le_hasSum (fiber tag hp (tag x)) x (fun j _ => by split <;> simp [pos])
  simpa using le

/-- Each observed label receives a share of the unit mass. -/
theorem probability (mass : HasSum p 1) (pos : ∀ i, 0 ≤ p i) (y : Y) :
    0 ≤ dist tag p y ∧ dist tag p y ≤ 1 := by
  have h := fiber tag mass.summable y
  exact ⟨h.nonneg (fun _ => by split <;> simp [pos]),
    hasSum_le (fun _ => by split <;> simp [pos]) h mass⟩

/-- A nonnegative countable sum is eventually above any strict lower
bound on its limit sum. A single finite partial sum witnesses the bound. -/
private theorem lower {f : ℕ → X → ℝ} (pos : ∀ n i, 0 ≤ f n i)
    (ok : ∀ n, Summable (f n)) (hp : Summable p)
    (lim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (p x)))
    {a : ℝ} (lt : a < ∑' i, p i) : ∀ᶠ n in atTop, a < ∑' i, f n i := by
  obtain ⟨s, hs⟩ := (hp.hasSum.eventually_const_lt lt).exists
  filter_upwards [(tendsto_finsetSum s (fun i _ => lim i)).eventually_const_lt hs] with n hn
  exact hn.trans_le ((ok n).sum_le_tsum s (fun i _ => pos n i))

/-- Pointwise convergence preserves the probability of every label when
no total mass is lost. Apply the lower bound also to its complement. -/
theorem dist_limit {f : ℕ → X → ℝ} (pos : ∀ n i, 0 ≤ f n i)
    (ok : ∀ n, HasSum (f n) 1) (hp : HasSum p 1)
    (lim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (p x))) (y : Y) :
    Tendsto (fun n => dist tag (f n) y) atTop (𝓝 (dist tag p y)) := by
  let mask (q : X → ℝ) (i : X) := if tag i = y then q i else 0
  have L (i : X) : Tendsto (fun n => mask (f n) i) atTop (𝓝 (mask p i)) := by
    unfold mask
    split
    · exact lim i
    · exact tendsto_const_nhds
  have M (n : ℕ) : HasSum (mask (f n)) (dist tag (f n) y) := fiber tag (ok n).summable y
  have P : HasSum (mask p) (dist tag p y) := fiber tag hp.summable y
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have lo := lower (f := fun n => mask (f n)) (fun n i => by unfold mask; split <;> simp [pos])
    (fun n => (M n).summable) P.summable L
    (a := dist tag p y - ε) (by rw [P.tsum_eq]; linarith)
  -- Control the opposite inequality by applying the same argument to the complement.
  have hi := lower (f := fun n i => f n i - mask (f n) i)
    (fun n i => by unfold mask; split <;> simp [pos])
    (fun n => ((ok n).sub (M n)).summable) (hp.sub P).summable
    (fun i => (lim i).sub (L i)) (a := 1 - dist tag p y - ε)
    (by rw [(hp.sub P).tsum_eq]; linarith)
  filter_upwards [lo, hi] with n a b
  rw [(M n).tsum_eq] at a
  rw [((ok n).sub (M n)).tsum_eq] at b
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

variable [Fintype Y]

/-- Summing the surprise of the label over inputs gives output entropy. -/
theorem surprise (hp : Summable p) :
    HasSum (fun x => -p x * log (dist tag p (tag x))) (FiniteEntropy.H (dist tag p)) := by
  have byLabel (y : Y) : HasSum
      (fun x => -(if tag x = y then p x else 0) * log (dist tag p y))
      (negMulLog (dist tag p y)) := (fiber tag hp y).neg.mul_right _
  apply (hasSum_sum (s := univ) (fun y _ => byLabel y)).congr_fun
  intro x
  simp [ite_mul]

/-- Deterministic observation cannot increase entropy. -/
theorem le_input (hp : Summable p) (pos : ∀ i, 0 ≤ p i)
    (ent : Summable fun i => negMulLog (p i)) :
    FiniteEntropy.H (dist tag p) ≤ ∑' i, negMulLog (p i) := by
  apply hasSum_le _ (surprise tag hp) ent.hasSum
  intro x
  rcases (pos x).eq_or_lt with h | h
  · simp [← h]
  · exact mul_le_mul_of_nonpos_left (log_le_log h (dominates tag hp pos x)) (neg_nonpos.mpr h.le)

end ObservedEntropy
