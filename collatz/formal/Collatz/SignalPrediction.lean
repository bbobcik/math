module

public import Collatz.ConditionalSignal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic prediction of ternary digits

Quadratic prediction on countable samples. The conditional law
maximizes the expected score among forecasts based on the same history.
This gives a refinement inequality even for history-dependent relabeling.
-/

@[expose] public section
noncomputable section
namespace Information.Sample
open ObservedEntropy Finset TritPrice
variable {X I J : Type} [DecidableEq I] [DecidableEq J] (s : Sample X)
  (e : X → I) (a : X → ZMod 3)

/-- Pull a nonnegative observable back to the original sample. -/
theorem pull_sum {g : I → ℝ} (pos : ∀ i, 0 ≤ g i) {v : ℝ}
    (h : HasSum (fun i => s.weight e i * g i) v) :
    HasSum (fun x => s.p x * g (e x)) v := by
  let f (z : I × X) := if e z.2 = z.1 then s.p z.2 * g z.1 else 0
  have t : HasSum f v := by
    apply StationaryWords.sum_rows _ _ h
    · intro z; unfold f; split <;> [exact mul_nonneg (s.pos _) (pos _); exact le_rfl]
    intro i
    simpa [f, ite_mul, weight] using (fiber e s.total.summable i).mul_right (g i)
  apply (Equiv.prodComm X I).hasSum_iff.mpr t |>.prod_fiberwise
  intro x
  apply (hasSum_ite_eq' (e x) (s.p x * g (e x))).congr_fun
  intro i
  simp [f]
  split <;> simp_all only

/-- Mean collision probability, expressed in terms of strength. -/
theorem collisions :
    HasSum (fun i => s.weight e i * ∑ y, s.cond e a i y ^ 2)
      ((2 * s.strength e a + 1) / 3) := by
  apply ((((s.strength_sum e a).mul_left 2).add (s.weights e)).div_const 3).congr_fun
  intro i
  unfold signal
  ring

/-- The probability forecast assigned to the realized trit. -/
theorem realized :
    HasSum (fun x => s.p x * s.cond e a (e x) (a x))
      ((2 * s.strength e a + 1) / 3) := by
  apply s.pull_sum (fun x => (e x, a x)) (g := fun z => s.cond e a z.1 z.2)
    (fun z => s.cond_pos e a _ _)
  apply StationaryWords.sum_rows _ _ (s.collisions e a)
  · intro z; exact mul_nonneg (s.weight_pos _ _) (s.cond_pos _ _ _ _)
  intro i
  rw [mul_sum]
  apply (hasSum_fintype _).congr_fun
  intro y
  rw [sq, ← mul_assoc, s.factor]; rfl

/-- Push a nonnegative observable to the distribution of its labels. -/
theorem push_sum {g : I → ℝ} (pos : ∀ i, 0 ≤ g i) {v : ℝ}
    (h : HasSum (fun x => s.p x * g (e x)) v) :
    HasSum (fun i => s.weight e i * g i) v := by
  let f (z : I × X) := if e z.2 = z.1 then s.p z.2 * g z.1 else 0
  have t : HasSum f v := by
    apply StationaryWords.sum_cols _ _ h
    · intro z; unfold f; split <;> [exact mul_nonneg (s.pos _) (pos _); exact le_rfl]
    intro x
    apply (hasSum_ite_eq' (e x) (s.p x * g (e x))).congr_fun
    intro i
    unfold f
    split <;> simp_all only
  apply t.prod_fiberwise
  intro i
  simpa [f, ite_mul, weight] using (fiber e s.total.summable i).mul_right (g i)

/-- A predictor using the coarse history can still be used with a finer history. -/
theorem strength_refine (b : X → J) (r : J → I) (h : ∀ x, r (b x) = e x) :
    s.strength e a ≤ s.strength b a := by
  let p (j : J) := s.cond e a (r j)
  let c := (2 * s.strength e a + 1) / 3
  have norm : HasSum (fun j => s.weight b j * ∑ y, p j y ^ 2) c := by
    apply s.push_sum b (g := fun j => ∑ y, p j y ^ 2) (fun j => by positivity)
    simp only [p, h]
    exact s.pull_sum e (g := fun i => ∑ y, s.cond e a i y ^ 2) (fun i => by positivity)
      (s.collisions e a)
  -- Expand the cross term under the finer conditioning before comparing squared norms.
  have dot : HasSum (fun j => s.weight b j * ∑ y, s.cond b a j y * p j y) c := by
    have d := s.push_sum (fun x => (b x, a x)) (g := fun z => p z.1 z.2)
      (fun z => s.cond_pos e a _ _) (v := c) (by simp only [p, h]; exact s.realized e a)
    apply d.prod_fiberwise
    intro j
    rw [mul_sum]
    apply (hasSum_fintype _).congr_fun
    intro y
    rw [← mul_assoc, s.factor]; rfl
  have bound : 2 * c ≤ (2 * s.strength b a + 1) / 3 + c := by
    apply hasSum_le _ (dot.mul_left 2) ((s.collisions b a).add norm)
    intro j
    rw [mul_left_comm, ← mul_add, mul_sum, ← sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (s.weight_pos _ _)
    exact sum_le_sum fun y _ => by nlinarith [sq_nonneg (s.cond b a j y - p j y)]
  unfold c at bound
  linarith

/-- A bijective change of samples and an observation with the same
fibers preserve the probability of the realized label. -/
theorem weight_change {Y : Type} (t : Sample Y) (f : Y ≃ X)
    (mass : ∀ y, t.p y = s.p (f y)) (b : Y → J)
    (eq : ∀ y z, b y = b z ↔ e (f y) = e (f z)) (y : Y) :
    t.weight b (b y) = s.weight e (e (f y)) := by
  unfold weight ObservedEntropy.dist
  rw [← f.tsum_eq]
  simp only [eq, mass]

/-- The same trit partition in each history gives the same strength.
No permutation has to be chosen on unused labels. -/
theorem strength_change {Y : Type} (t : Sample Y) (f : Y ≃ X)
    (mass : ∀ y, t.p y = s.p (f y)) (b : Y → J) (c : Y → ZMod 3)
    (eq : ∀ y z, b y = b z ↔ e (f y) = e (f z))
    (same : ∀ y z, b y = b z → (c y = c z ↔ a (f y) = a (f z))) :
    t.strength b c = s.strength e a := by
  have joint := s.weight_change (fun x => (e x, a x)) t f mass (fun y => (b y, c y))
    (by intro y z; simp only [Prod.mk.injEq, ← eq]; exact and_congr_right (same y z))
  have h := (t.realized b c).unique ((f.hasSum_iff.mpr (s.realized e a)).congr_fun (by
    intro y
    symm
    change s.p (f y) * (s.weight (fun x => (e x, a x)) (e (f y), a (f y)) /
      s.weight e (e (f y))) = t.p y * (t.weight (fun z => (b z, c z)) (b y, c y) / t.weight b (b y))
    rw [joint, s.weight_change e t f mass b eq, mass]))
  linarith

end Information.Sample
