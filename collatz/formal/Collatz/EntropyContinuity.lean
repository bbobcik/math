module

public import Collatz.CountableEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuity under a mean cost bound

Continuity of entropy for distributions with bounded expected cost.
On a tuple of gaps take the sum of the gaps as cost. The proof uses
finite sums only for moment bounds, so it allows loss of mean in a limit.
-/

@[expose] public section
noncomputable section
namespace GapEntropy
open Real Filter Topology Finset

variable {X Y : Type*}

/-- Exponential reference weights must be summable at every positive price. -/
def Light (c : X → ℝ) : Prop := ∀ d : ℝ, 0 < d → Summable fun x => exp (-d * c x)

/-- A single gap, indexed by its number of doubles. -/
theorem gapLight : Light (fun i : ℕ => (i : ℝ) + 1) := by
  intro d hd
  have h := summable_geometric_of_lt_one (exp_pos (-d)).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))
  apply (h.mul_right (exp (-d))).congr
  intro i
  rw [← exp_natCast_mul, ← exp_add]
  congr 1
  ring

/-- Add costs on products. Iteration handles any fixed number of gaps. -/
theorem Light.prod {c : X → ℝ} {b : Y → ℝ} (hc : Light c) (hb : Light b) :
    Light (fun z : X × Y => c z.1 + b z.2) := by
  intro d hd
  apply ((hc d hd).mul_of_nonneg (hb d hd) (fun _ => (exp_pos _).le)
    (fun _ => (exp_pos _).le)).congr
  intro z
  rw [mul_add, exp_add]

/-- Every finite partial moment is bounded. This condition is closed
under pointwise convergence, without assuming convergence of means. -/
def Controlled (c p : X → ℝ) (A : ℝ) : Prop :=
  (∀ x, 0 ≤ p x ∧ p x ≤ 1) ∧ ∀ s : Finset X, ∑ x ∈ s, p x * c x ≤ A

variable {c p : X → ℝ} {A : ℝ}

/-- Pointwise convergence preserves the common control on the distributions. -/
theorem controlled_limit {f : ℕ → X → ℝ} (h : ∀ n, Controlled c (f n) A)
    (lim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (p x))) : Controlled c p A := by
  refine ⟨fun x => ⟨ge_of_tendsto (lim x) (Eventually.of_forall fun n => ((h n).1 x).1),
    le_of_tendsto (lim x) (Eventually.of_forall fun n => ((h n).1 x).2)⟩, fun s => ?_⟩
  exact le_of_tendsto (tendsto_finsetSum s fun i _ => (lim i).mul_const (c i))
    (Eventually.of_forall fun n => (h n).2 s)

/-- Compare one atom with its unnormalized exponential weight. -/
private theorem atom {x : ℝ} (hx : 0 ≤ x) (d t : ℝ) :
    negMulLog x ≤ exp (-d * t) + d * (x * t) := by
  by_cases eq : x = exp (-d * t)
  · simp only [eq, negMulLog_def, log_exp]
    nlinarith [exp_pos (-d * t)]
  have l := FiniteEntropy.strict_loss hx (exp_pos (-d * t)) eq
  unfold FiniteEntropy.loss at l
  rw [log_exp] at l
  linarith

/-- Truncating to s costs at most the reference tail plus d times the
moment bound. First choose d small, then increase s at that fixed d. -/
theorem truncate (hc : Light c) (h : Controlled c p A) {d : ℝ} (hd : 0 < d)
    (s : Finset X) :
    Summable (fun x => negMulLog (p x)) ∧
    (∑' x, negMulLog (p x)) ≤ (∑ x ∈ s, negMulLog (p x)) +
      ((∑' x, exp (-d * c x)) - ∑ x ∈ s, exp (-d * c x)) + d * A := by
  classical
  have pos (x : X) := negMulLog_nonneg (h.1 x).1 (h.1 x).2
  suffices bound : ∀ u : Finset X, (∑ x ∈ u, negMulLog (p x)) ≤
      (∑ x ∈ s, negMulLog (p x)) + ((∑' x, exp (-d * c x)) - ∑ x ∈ s, exp (-d * c x)) + d * A from
    ⟨summable_of_sum_le pos bound, Real.tsum_le_of_sum_le pos bound⟩
  intro u
  let v := s ∪ u
  have sub : s ⊆ v := subset_union_left
  have lo := sum_le_sum_of_subset_of_nonneg (show u ⊆ v from subset_union_right)
    (fun x _ _ => pos x)
  have tail := sum_le_sum (s := v \ s) (fun x _ => atom (h.1 x).1 d (c x))
  rw [sum_add_distrib, ← mul_sum, sum_sdiff_eq_sub sub, sum_sdiff_eq_sub sub] at tail
  have hi := (hc d hd).sum_le_tsum v (fun _ _ => (exp_pos _).le)
  linarith [mul_le_mul_of_nonneg_left (h.2 (v \ s)) hd.le]

/-- Uniform moment control upgrades pointwise convergence to convergence
of entropy. No independence or finite support is required. -/
theorem entropy_limit {f : ℕ → X → ℝ} (hc : Light c) (h : ∀ n, Controlled c (f n) A)
    (lim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (p x))) :
    Tendsto (fun n => ∑' x, negMulLog (f n x)) atTop (𝓝 (∑' x, negMulLog (p x))) := by
  have hp := controlled_limit h lim
  have ha : 0 ≤ A := by simpa using hp.2 ∅
  apply Metric.tendsto_nhds.mpr
  intro ε he
  -- Reserve a uniform error for the tails before choosing the finite truncation.
  let d := ε / 4 / (A + 1)
  have hd : 0 < d := div_pos (by linarith) (by linarith)
  have cost : d * (A + 1) = ε / 4 := div_mul_cancel₀ _ (by linarith)
  obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp (hc d hd).hasSum (ε / 4) (by linarith)).exists
  rw [Real.dist_eq, abs_lt] at hs
  have approx {q : X → ℝ} (hq : Controlled c q A) :
      0 ≤ (∑' x, negMulLog (q x)) - ∑ x ∈ s, negMulLog (q x) ∧
      (∑' x, negMulLog (q x)) - ∑ x ∈ s, negMulLog (q x) ≤ ε / 2 := by
    obtain ⟨ok, upper⟩ := truncate hc hq hd s
    exact ⟨sub_nonneg.mpr (ok.sum_le_tsum s (fun x _ =>
      negMulLog_nonneg (hq.1 x).1 (hq.1 x).2)), by linarith [hs.1]⟩
  have partials := tendsto_finsetSum s fun i _ =>
    (continuous_negMulLog.tendsto (p i)).comp (lim i)
  filter_upwards [Metric.tendsto_nhds.mp partials (ε / 2) (by linarith)] with n hn
  simp only [Function.comp_apply, Real.dist_eq, abs_lt] at hn ⊢
  obtain ⟨a, b⟩ := approx (h n)
  obtain ⟨u, v⟩ := approx hp
  constructor <;> linarith [hn.1, hn.2]

end GapEntropy
