module

public import Collatz.EntropyContinuity
public import Collatz.ExtremeSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stationarity in terms of cylinder probabilities

Stationary processes represented by finite word probabilities.
A word records the number of doubles before each odd step, so index i
has cost i+1. Both consistency equations are needed for stationarity.
At bounded mean, cylinder limits preserve them even on an infinite alphabet.
-/

@[expose] public section
noncomputable section
namespace StationaryWords
open Filter Topology Finset

/-- Assign a cylinder mass to each finite gap list, with consistency imposed separately. -/
abbrev Law := List ℕ → ℝ

/-- Left and right refinements each exhaust the probability of a word. -/
def Stationary (p : Law) : Prop :=
  p [] = 1 ∧ (∀ w, 0 ≤ p w ∧ p w ≤ 1) ∧
  ∀ w, HasSum (fun i => p (i :: w)) (p w) ∧ HasSum (fun i => p (w ++ [i])) (p w)

/-- Bound the first moment by testing all finite partial sums. -/
def Bounded (A : ℝ) (p : Law) : Prop :=
  Stationary p ∧ GapEntropy.Controlled (fun i : ℕ => (i : ℝ) + 1) (fun i => p [i]) A

variable {p : Law} {A : ℝ}

/-- Forgetting either end of a word can only increase its probability. -/
theorem ends (h : Stationary p) (i : ℕ) (w : List ℕ) :
    p (i :: w) ≤ p w ∧ p (w ++ [i]) ≤ p w :=
  ⟨le_hasSum (h.2.2 w).1 i (fun _ _ => (h.2.1 _).1),
   le_hasSum (h.2.2 w).2 i (fun _ _ => (h.2.1 _).1)⟩

/-- A refinement by symbol i on either side costs no more mass than
the single-symbol cylinder. This supplies a common tail estimate. -/
theorem marginal (h : Stationary p) (i : ℕ) (w : List ℕ) :
    p (i :: w) ≤ p [i] ∧ p (w ++ [i]) ≤ p [i] := by
  constructor
  · induction w using List.reverseRecOn with
    | nil => exact le_rfl
    | append_singleton w a ih => exact (ends h a (i :: w)).2.trans ih
  · induction w with
    | nil => exact le_rfl
    | cons a w ih => exact (ends h a (w ++ [i])).1.trans ih

/-- Multiplying by the cutoff avoids division at zero. -/
theorem tail (h : Bounded A p) {f : ℕ → ℝ} {a : ℝ}
    (mass : HasSum f a) (pos : ∀ i, 0 ≤ f i) (dom : ∀ i, f i ≤ p [i]) (k : ℕ) :
    (∑ i ∈ range k, f i) ≤ a ∧ (a - ∑ i ∈ range k, f i) * (k + 1 : ℝ) ≤ A := by
  have rest := (hasSum_nat_add_iff' k).mpr mass
  refine ⟨sub_nonneg.mp (rest.nonneg fun i => pos _), ?_⟩
  have b := rest.mul_right ((k : ℝ) + 1)
  rw [← b.tsum_eq]
  apply b.summable.tsum_le_of_sum_le
  intro u
  let e : ℕ ↪ ℕ := ⟨fun i => i + k, fun _ _ he => Nat.add_right_cancel he⟩
  apply le_trans _ (h.2.2 (u.map e))
  rw [sum_map]
  apply sum_le_sum
  intro i _
  change f (i + k) * _ ≤ p [i + k] * ((↑(i + k) : ℝ) + 1)
  push_cast
  exact mul_le_mul (dom _) (by linarith [Nat.cast_nonneg (α := ℝ) i])
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (h.1.2.1 _).1

/-- The finite tail inequalities recover a genuine infinite sum. -/
theorem recover_sum {f : ℕ → ℝ} {a : ℝ} (pos : ∀ i, 0 ≤ f i)
    (bounds : ∀ k : ℕ, (∑ i ∈ range k, f i) ≤ a ∧
      (a - ∑ i ∈ range k, f i) * (k + 1 : ℝ) ≤ A) : HasSum f a := by
  apply (hasSum_iff_tendsto_nat_of_nonneg pos a).mpr
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N, hN⟩ := exists_nat_gt (A / ε)
  filter_upwards [eventually_ge_atTop N] with k hk
  have big := (div_lt_iff₀ he).mp (hN.trans_le (by exact_mod_cast hk : (N : ℝ) ≤ k))
  obtain ⟨lo, hi⟩ := bounds k
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr lo)]
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) k)]

/-- Pass to a cylinder limit by taking finite sums before the limit. -/
theorem sum_limit {f : ℕ → ℕ → ℝ} {a : ℕ → ℝ} {g : ℕ → ℝ} {b : ℝ}
    (pos : ∀ i, 0 ≤ g i) (lim : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (g i)))
    (total : Tendsto a atTop (𝓝 b))
    (bounds : ∀ n k : ℕ, (∑ i ∈ range k, f n i) ≤ a n ∧
      (a n - ∑ i ∈ range k, f n i) * (k + 1 : ℝ) ≤ A) : HasSum g b := by
  apply recover_sum (A := A) pos
  intro k
  have s := tendsto_finsetSum (range k) (fun i _ => lim i)
  exact ⟨le_of_tendsto_of_tendsto' s total (fun n => (bounds n k).1),
    le_of_tendsto ((total.sub s).mul_const _) (Eventually.of_forall fun n => (bounds n k).2)⟩

/-- Bounded mean prevents escape of mass at either end of every cylinder. -/
theorem compact (A : ℝ) : IsCompact {p : Law | Bounded A p} := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := 0) (b := fun _ => (1 : ℝ)))
  · apply IsSeqClosed.isClosed
    intro f p hf lim
    have H (n : ℕ) : Bounded A (f n) := hf n
    have L := tendsto_pi_nhds.mp lim
    have prob (w : List ℕ) : 0 ≤ p w ∧ p w ≤ 1 :=
      ⟨ge_of_tendsto (L w) (Eventually.of_forall fun n => ((H n).1.2.1 w).1),
       le_of_tendsto (L w) (Eventually.of_forall fun n => ((H n).1.2.1 w).2)⟩
    have one : p [] = 1 := tendsto_nhds_unique (L [])
      (tendsto_const_nhds.congr (fun n => (H n).1.1.symm))
    refine ⟨⟨one, prob, ?_⟩, GapEntropy.controlled_limit (f := fun n i => f n [i])
      (fun n => (H n).2) (fun i => L [i])⟩
    intro w
    constructor
    · exact sum_limit (A := A) (f := fun n i => f n (i :: w))
        (fun i => (prob _).1) (fun i => L (i :: w)) (L w)
        (fun n => tail (H n) ((H n).1.2.2 w).1 (fun _ => ((H n).1.2.1 _).1)
          (fun i => (marginal (H n).1 i w).1))
    · exact sum_limit (A := A) (f := fun n i => f n (w ++ [i]))
        (fun i => (prob _).1) (fun i => L (w ++ [i])) (L w)
        (fun n => tail (H n) ((H n).1.2.2 w).2 (fun _ => ((H n).1.2.1 _).1)
          (fun i => (marginal (H n).1 i w).2))
  · exact fun _ h => ⟨fun w => (h.1.2.1 w).1, fun w => (h.1.2.1 w).2⟩

/-- At the limit the mean can decrease. The one-symbol entropy still
converges, even on a sequence where some mean is lost. -/
theorem symbol_entropy {f : ℕ → Law} (h : ∀ n, Bounded A (f n))
    (lim : Tendsto f atTop (𝓝 p)) :
    Tendsto (fun n => ∑' i, Real.negMulLog (f n [i])) atTop
      (𝓝 (∑' i, Real.negMulLog (p [i]))) :=
  GapEntropy.entropy_limit (f := fun n i => f n [i]) GapEntropy.gapLight
    (fun n => (h n).2) (fun i => tendsto_pi_nhds.mp lim [i])

/-- An extreme law admits no proper split into two distinct members. -/
def Extreme (S : Set Law) (x : Law) : Prop :=
  ∀ y ∈ S, ∀ z ∈ S, ∀ t : ℝ, 0 < t → t < 1 →
    (∀ w, x w = t * y w + (1 - t) * z w) → y = z

/-- Cylinder coordinates separate laws. Apply this to a charged entropy
objective after proving its level compactness and affinity. -/
theorem select {S : Set Law} (ne : S.Nonempty) (g : Law → ℝ)
    (level : ∀ t, IsCompact {x ∈ S | t ≤ g x})
    (affine : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ t : ℝ, 0 < t → t < 1 →
      (∀ w, x w = t * y w + (1 - t) * z w) → g x = t * g y + (1 - t) * g z) :
    ∃ x ∈ S, IsMaxOn g S x ∧ Extreme S x := by
  obtain ⟨e, onto⟩ := exists_surjective_nat (List ℕ)
  obtain ⟨x, hx, maximal, ex⟩ := ExtremeSelection.affine_max ne g level
    (f := fun i x => x (e i)) (fun i => continuous_apply _)
    (fun y _ z _ eq => funext (fun w => by obtain ⟨i, rfl⟩ := onto w; exact eq i))
    (fun x hx y hy z hz t a b mix => affine x hx y hy z hz t a b
      (fun w => by obtain ⟨i, rfl⟩ := onto w; exact mix i))
  exact ⟨x, hx, maximal, fun y hy z hz t a b mix => ex y hy z hz t a b (fun i => mix (e i))⟩

end StationaryWords
