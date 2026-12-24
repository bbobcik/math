module

public import Collatz.PeriodicPrediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Predicting labels inside a finite word

A common terminal residue determines the label of each complete
window once the earlier gaps are known. Compare the log class sizes of
the original finite histories with prediction under their periodic law.
-/

@[expose] public section
noncomputable section
namespace StationaryWords
open Real Finset

variable {X J : Type*} (T : Equiv.Perm X) (label : X → ℕ)

/-- Reading in two stages amounts to concatenation, including at the join. -/
theorem read_add (i k : ℕ) (x : X) : read T label (i + k) x =
    read T label i x ++ read T label k (T^[i] x) := by
  induction i generalizing x with
  | zero => simp [read]
  | succ i ih =>
    rw [Nat.succ_add, read, ih, read, List.cons_append, Function.iterate_succ_apply]

/-- Split a trajectory at time i and start the second observation at the shifted state. -/
theorem window_join (i k : ℕ) (x : X) : window T label (k + i) x =
    Word.join i k (window T label i x, window T label k (T^[i] x)) := by
  apply Word.list_injective
  rw [Word.list_join, list_window, list_window, list_window, Nat.add_comm, read_add]

/-- Every shorter initial segment inherits equality of labels. -/
theorem initial {m i : ℕ} (h : i ≤ m) {x y : X}
    (e : digits m (window T label m x) = digits m (window T label m y)) :
    digits i (window T label i x) = digits i (window T label i y) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm i k, window_join, window_join] at e
  exact (decodes i k).1 (_, _) (_, _) e

/-- At the same initial label, a shared prefix determines the label
for the next k symbols. The condition i+k ≤ m excludes wrapping. -/
theorem known_label {m i k : ℕ} (h : i + k ≤ m) {x y : X}
    (e : digits m (window T label m x) = digits m (window T label m y))
    (same : read T label i x = read T label i y) :
    digits k (window T label k (T^[i] x)) = digits k (window T label k (T^[i] y)) := by
  have a := initial T label (show k + i ≤ m by omega) e
  have b : window T label i x = window T label i y :=
    Word.list_injective i (by rwa [list_window, list_window])
  rw [window_join, window_join, b] at a
  exact (decodes i k).2 _ _ _ a

variable [Fintype X] [Fintype J] (w : X → ℝ) (start : J → X)

/-- Remaining log class sizes summed over original words. The phase
is fixed at the actual start for this statistic. -/
def uncertainty (i : ℕ) := ∑ j, PrefixCost.remaining (fun a => read T label i (start a)) j

/-- Prediction loss for the k symbols beginning at position i. -/
def lossAt (k i : ℕ) := ∑ j, -log (predict T label w k (T^[i] (start j)))

/-- With a shared digit label, the loss on this window covers the drop in uncertainty. -/
theorem window_cost (pos : ∀ x, 0 < w x) (law : periodic T label w ∈ domain)
    {m k i : ℕ} (fit : i + k ≤ m)
    (common : ∀ a b, digits m (window T label m (start a)) =
      digits m (window T label m (start b))) :
    uncertainty T label start i - uncertainty T label start (i + k) ≤
      lossAt T label w start k i := by
  classical
  have st := stationary law
  apply PrefixCost.predicted _ _ _ (fun j => predict_pos T label w pos law k (T^[i] (start j)))
  apply PrefixCost.label_budget _ _ (fun j => window T label k (T^[i] (start j)))
    (digits k) _ _ (fun v => (st.2.1 (Word.list k v)).1) (Word.total st k).summable
  · intro a b same eq
    rw [read_add, read_add, same, ← list_window, ← list_window, eq, list_window, list_window]
  · intro a b same
    exact known_label T label fit (common a b) same

omit [Fintype X] in
/-- One step has at most L possible labels. -/
theorem single_cost {i L : ℕ} (hl : 0 < L)
    (small : ∀ j, label (T^[i] (start j)) < L) :
    uncertainty T label start i - uncertainty T label start (i + 1) ≤
      (Fintype.card J : ℝ) * log L := by
  have bound := PrefixCost.alphabet (fun j => read T label i (start j))
    (fun j => read T label (i + 1) (start j)) (fun j => label (T^[i] (start j)))
    (range L) (nonempty_range_iff.mpr hl.ne') (fun j => mem_range.mpr (small j))
    (fun a b same eq => by rw [read_next, read_next, same, eq])
  rwa [card_range] at bound

/-- Summing all phases pays for k copies of the original information,
up to the two incomplete ends of the interval. -/
theorem all_phases (pos : ∀ x, 0 < w x) (law : periodic T label w ∈ domain)
    {m k L : ℕ} (hk : k ≤ m) (hl : 0 < L)
    (small : ∀ i < m, ∀ j, label (T^[i] (start j)) < L)
    (inj : Function.Injective (fun j => read T label m (start j)))
    (common : ∀ a b, digits m (window T label m (start a)) =
      digits m (window T label m (start b))) :
    k * ((Fintype.card J : ℝ) * log (Fintype.card J)) -
      2 * (k : ℝ) ^ 2 * ((Fintype.card J : ℝ) * log L) ≤ ∑ i ∈ range m,
          lossAt T label w start k i := by
  classical
  have first : uncertainty T label start 0 = (Fintype.card J : ℝ) * log (Fintype.card J) := by
    simp [uncertainty, PrefixCost.remaining, PrefixCost.cell, read]
  have last : uncertainty T label start m = 0 := by
    unfold uncertainty
    apply sum_eq_zero
    intro j _
    have eq : PrefixCost.cell (fun a => read T label m (start a)) j = {j} := by
      ext a
      simp only [PrefixCost.cell, mem_filter, mem_univ, true_and, mem_singleton]
      exact inj.eq_iff
    simp [PrefixCost.remaining, eq]
  rw [← first]
  -- Sum over offsets to count the interior windows at full multiplicity.
  apply PrefixCost.sliding hk (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
    last (fun i hi => single_cost T label start hl (small i hi))
    (fun _ fit => window_cost T label w start pos law fit common)
  intro i
  have st := stationary law
  exact sum_nonneg fun _ _ => ObservedEntropy.surprise_nonneg (digits k)
    (Word.total st k).summable (fun _ => (st.2.1 _).1) _

end StationaryWords
