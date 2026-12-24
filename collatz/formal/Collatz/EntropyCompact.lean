module

public import Collatz.EntropyAddition
import Mathlib.Tactic.Linarith

/-!
# Uniform entropy gain by compactness

Compactness upgrades strict entropy gain to a uniform bound for
each fixed digit window. The constant may depend on the window length.
All logarithms are natural, so a trit has maximum entropy log 3.
-/

@[expose] public section
noncomputable section
namespace FiniteEntropy
open Real Finset

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Entropy extends continuously to the boundary of the simplex. -/
theorem continuous_H : Continuous (H (X := X)) := by
  exact continuous_finsetSum _ fun i _ => continuous_negMulLog.comp (continuous_apply i)

omit [Fintype X] in
/-- Each row marginal depends continuously on the entries of the finite table. -/
theorem continuous_row : Continuous (row (X := X) (Y := Y)) := by
  apply continuous_pi_iff.mpr
  intro i
  exact continuous_finsetSum _ fun j _ => (continuous_apply j).comp (continuous_apply i)

omit [Fintype Y] in
/-- Column sums give the same continuity for the second marginal. -/
theorem continuous_col : Continuous (col (X := X) (Y := Y)) := by
  apply continuous_pi_iff.mpr
  intro j
  exact continuous_finsetSum _ fun i _ => (continuous_apply j).comp (continuous_apply i)

/-- Grouping entries by an observed tag is a finite sum in each output cell. -/
theorem continuous_observe {T : Type*} [DecidableEq T] (tag : Y → T) :
    Continuous (observe tag) := by
  apply continuous_pi_iff.mpr
  intro t
  apply continuous_finsetSum
  intro y _
  by_cases e : tag y = t
  · simp only [e]
    exact continuous_apply _
  · simp only [ite_eq_right e]
    exact continuous_const

/-- Mutual information varies continuously even as some cells lose all mass. -/
theorem continuous_info : Continuous (info (X := X) (Y := Y)) :=
  ((continuous_H.comp continuous_row).add (continuous_H.comp continuous_col)).sub
    (continuous_finsetSum _ fun x _ => continuous_H.comp (continuous_apply x))

/-- The probability simplex is a closed subset of a finite cube. -/
theorem compact_laws : IsCompact {p : X → Y → ℝ | Law p} := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := 0) (b := fun _ _ => (1 : ℝ)))
  · have hn : IsClosed {p : X → Y → ℝ | ∀ x y, 0 ≤ p x y} := by
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro x
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun y =>
        isClosed_le continuous_const ((continuous_apply y).comp (continuous_apply x))
    exact hn.inter (isClosed_eq (continuous_finsetSum _ fun x _ =>
      (continuous_apply x).comp continuous_row) continuous_const)
  · intro p hp
    change Law p at hp
    refine ⟨hp.1, fun x y => ?_⟩
    have r : p x y ≤ row p x := single_le_sum (f := p x) (fun i _ => hp.1 x i) (mem_univ y)
    exact r.trans ((single_le_sum (f := row p) (fun i _ => hp.rows i) (mem_univ x)).trans_eq hp.2)

/-- A positive continuous cost on closed entropy constraints has a
uniform positive lower bound. Empty constraint sets cause no exception. -/
theorem uniform_cost {T : Type*} [Fintype T] [DecidableEq T] (tag : Y → T)
    (A B : ℝ) {cost : (X → Y → ℝ) → ℝ} (hc : Continuous cost)
    (pos : ∀ p, Law p → H (row p) ≤ A → B ≤ H (observe tag (col p)) → 0 < cost p) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ p, Law p → H (row p) ≤ A →
      B ≤ H (observe tag (col p)) → ξ ≤ cost p := by
  let S := {p : X → Y → ℝ | Law p ∧ H (row p) ≤ A ∧ B ≤ H (observe tag (col p))}
  have compact : IsCompact S := compact_laws.inter_right
    ((isClosed_le (continuous_H.comp continuous_row) continuous_const).inter
      (isClosed_le continuous_const (continuous_H.comp ((continuous_observe tag).comp
          continuous_col))))
  by_cases ne : S.Nonempty
  · obtain ⟨p, hp, minimal⟩ := compact.exists_isMinOn ne hc.continuousOn
    exact ⟨cost p, pos p hp.1 hp.2.1 hp.2.2, fun _ h a b => minimal ⟨h, a, b⟩⟩
  · exact ⟨1, one_pos, fun p h a b => False.elim (ne ⟨p, h, a, b⟩)⟩

/-- Uniform gain with an explicit penalty for dependence. The first
marginal has an entropy deficit and the second has an active low trit.
This avoids selecting and discarding high-information histories. -/
theorem trit_gain {n : ℕ} [NeZero n] (tag : ZMod (3 ^ n) →+* ZMod 3)
    {A B : ℝ} (ha : A < log (Fintype.card (ZMod (3 ^ n)))) (hb : 0 < B) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ p : ZMod (3 ^ n) → ZMod (3 ^ n) → ℝ, Law p → H (row p) ≤ A →
      B ≤ H (observe tag (col p)) →
      ξ - 2 * info p ≤ H (row (shear p)) - H (row p) := by
  have hs : Continuous (shear (G := ZMod (3 ^ n))) := by
    exact continuous_pi_iff.mpr fun s => continuous_pi_iff.mpr fun y =>
      (continuous_apply y).comp (continuous_apply (s - y))
  obtain ⟨ξ, hξ, lower⟩ := uniform_cost tag A B
    (continuous_info.add (continuous_info.comp hs))
    (fun _ h a b => positive_cost tag h (a.trans_lt ha) (hb.trans_le b))
  refine ⟨ξ, hξ, ?_⟩
  intro p h a b
  rw [gain]
  have e : ξ ≤ info p + info (shear p) := lower p h a b
  linarith

end FiniteEntropy
