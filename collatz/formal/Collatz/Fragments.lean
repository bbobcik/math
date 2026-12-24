module

public import Collatz.StationaryPressure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Selected fragments of stationary samples

A selected part of a stationary sample need not be stationary.
If it becomes stationary in the limit, extremality forces its cylinder
masses to be in the same proportion as its total mass.
-/

@[expose] public section
noncomputable section
namespace StationaryWords
open Filter Topology Finset

/-- Left and right consistency without requiring mass one. -/
def Consistent (q : Law) : Prop :=
  ∀ w, HasSum (fun i => q (i :: w)) (q w) ∧ HasSum (fun i => q (w ++ [i])) (q w)

variable {p q : Law}

/-- A nonnegative consistent fragment has no cylinder heavier than its root. -/
theorem Consistent.le_root (h : Consistent q) (pos : ∀ w, 0 ≤ q w) (w : List ℕ) :
    q w ≤ q [] := by
  induction w with
  | nil => exact le_rfl
  | cons i w ih => exact (le_hasSum (h w).1 i (fun _ _ => pos _)).trans ih

/-- Domination passes a finite first moment to the normalized fragment. -/
theorem normalize_fragment (hp : p ∈ domain) (hq : Consistent q)
    (dom : ∀ w, 0 ≤ q w ∧ q w ≤ p w) (pos : 0 < q []) :
    (fun w => q w / q []) ∈ domain := by
  obtain ⟨A, h⟩ := hp
  have prob (w : List ℕ) : 0 ≤ q w / q [] ∧ q w / q [] ≤ 1 :=
    ⟨div_nonneg (dom w).1 pos.le, (div_le_one pos).mpr (hq.le_root (fun v => (dom v).1) w)⟩
  refine ⟨A / q [], ⟨div_self pos.ne', prob, fun w =>
    ⟨(hq w).1.div_const _, (hq w).2.div_const _⟩⟩, fun i => prob [i], ?_⟩
  intro s
  simp only [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right ((sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (dom [i]).2 (by positivity)).trans (h.2.2 s)) pos.le

/-- No invariant selection changes the distribution of words at an
extreme point. The endpoint cases include null and full selections. -/
theorem fragment_eq (hp : p ∈ domain) (ext : Extreme domain p) (hq : Consistent q)
    (dom : ∀ w, 0 ≤ q w ∧ q w ≤ p w) (w : List ℕ) : q w = q [] * p w := by
  have h := stationary hp
  let r : Law := fun v => p v - q v
  have hr : Consistent r := fun v =>
    ⟨(h.2.2 v).1.sub (hq v).1, (h.2.2 v).2.sub (hq v).2⟩
  have dr (v) : 0 ≤ r v ∧ r v ≤ p v :=
    ⟨sub_nonneg.mpr (dom v).2, sub_le_self _ (dom v).1⟩
  have total : r [] = 1 - q [] := by simp [r, h.1]
  rcases (dom []).1.eq_or_lt with zero | a
  · have le := hq.le_root (fun v => (dom v).1) w
    rw [← zero, zero_mul]
    linarith [(dom w).1]
  rcases (dr []).1.eq_or_lt with zero | b
  · have le := hr.le_root (fun v => (dr v).1) w
    have eq : q [] = 1 := by linarith
    rw [eq, one_mul]
    unfold r at le zero
    linarith [(dom w).2]
  -- Treat the selected and remaining masses as a decomposition of the original law.
  have mix (v) : p v = q [] * (q v / q []) + (1 - q []) * (r v / r []) := by
    rw [← total, mul_div_cancel₀ _ a.ne', mul_div_cancel₀ _ b.ne']
    unfold r
    ring
  have eq := ext _ (normalize_fragment hp hq dom a) _ (normalize_fragment hp hr dr b)
    (q []) a (by linarith) mix
  have same : q w / q [] = r w / r [] := congrFun eq w
  have e := mix w
  rw [← same] at e
  exact (div_eq_iff a.ne').mp (show q w / q [] = p w by linarith) |>.trans (mul_comm _ _)

/-- For an average over consecutive shifts, the discrepancy on the
left is the difference of the two ends divided by the sample length.
Refining on the right is exact even before taking the limit. -/
structure Selection (p : Law) (f : ℕ → Law) : Prop where
  /-- Each selected mass is bounded by the original cylinder mass. -/
  dom : ∀ n w, 0 ≤ f n w ∧ f n w ≤ p w
  /-- Consistency under extension holds before passing to a limit. -/
  right : ∀ n w, HasSum (fun i => f n (w ++ [i])) (f n w)
  /-- The discrepancy under a shift tends to zero on every fixed cylinder. -/
  drift : ∀ w, Tendsto (fun n => (∑' i, f n (i :: w)) - f n w) atTop (𝓝 0)

/-- Domination controls both infinite sums along every subsequence. -/
theorem Selection.limit {f : ℕ → Law} (s : Selection p f) (hp : p ∈ domain)
    {φ : ℕ → ℕ} (mono : StrictMono φ) (lim : Tendsto (f ∘ φ) atTop (𝓝 q))
    (pos : ∀ w, 0 ≤ q w) : Consistent q := by
  obtain ⟨A, h⟩ := hp
  have L := tendsto_pi_nhds.mp lim
  intro w
  have left (n : ℕ) : Summable (fun i => f (φ n) (i :: w)) :=
    Summable.of_nonneg_of_le (fun _ => (s.dom _ _).1) (fun _ => (s.dom _ _).2)
      (h.1.2.2 w).1.summable
  have t : Tendsto (fun n => ∑' i, f (φ n) (i :: w)) atTop (𝓝 (q w)) := by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      (((s.drift w).comp mono.tendsto_atTop).add (L w))
  constructor
  · exact sum_limit (A := A) (f := fun n i => f (φ n) (i :: w))
      (fun _ => pos _) (fun i => L _) t (fun n => tail h (left n).hasSum
        (fun _ => (s.dom _ _).1) (fun i => (s.dom _ _).2.trans (marginal h.1 i w).1))
  · exact sum_limit (A := A) (f := fun n i => f (φ n) (w ++ [i]))
      (fun _ => pos _) (fun i => L _) (L w) (fun n => tail h (s.right (φ n) w)
        (fun _ => (s.dom _ _).1) (fun i => (s.dom _ _).2.trans (marginal h.1 i w).2))

/-- The selected mass can vary arbitrarily with n. A fixed cylinder's
discrepancy still vanishes, including along selections of small mass. -/
theorem Selection.concentrates {f : ℕ → Law} (s : Selection p f) (hp : p ∈ domain)
    (ext : Extreme domain p) (w : List ℕ) :
    Tendsto (fun n => f n w - f n [] * p w) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let bad := Set.Icc (0 : Law) p ∩ {v : Law | ε ≤ dist (v w - v [] * p w) 0}
  have compactBad : IsCompact bad :=
    isCompact_Icc.inter_right (isClosed_le continuous_const
      (((continuous_apply w).sub ((continuous_apply []).mul continuous_const)).dist
          continuous_const))
  by_contra fail
  have often : ∃ᶠ n in atTop, f n ∈ bad := (not_eventually.mp fail).mono
    fun n hn => ⟨⟨fun v => (s.dom n v).1, fun v => (s.dom n v).2⟩, le_of_not_gt hn⟩
  obtain ⟨v, hv, φ, mono, lim⟩ := compactBad.tendsto_subseq' often
  have eq := fragment_eq hp ext (s.limit hp mono lim hv.1.1)
    (fun u => ⟨hv.1.1 u, hv.1.2 u⟩) w
  have le : ε ≤ dist (v w - v [] * p w) 0 := hv.2
  rw [eq, sub_self, dist_self] at le
  exact he.not_ge le

end StationaryWords
