module

public import Collatz.ParityPaths
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Weighted mass of finite parity-word sets and bounds for an event in a
middle time window. A word with r odd ticks has weight w^r. -/

@[expose] public section
namespace Collatz.InverseTree
open Finset

/-- Total weight of a finite collection of parity words. -/
def pathMass (w : ℝ) (s : Finset (List Bool)) : ℝ :=
  ∑ b ∈ s, w^(b.count true)

/-- Nonnegative weights make mass monotone under inclusion. -/
theorem pathMass_mono {w : ℝ} (hw : 0 ≤ w) {s t : Finset (List Bool)}
    (h : s ⊆ t) : pathMass w s ≤ pathMass w t := by
  apply Finset.sum_le_sum_of_subset_of_nonneg h
  intro x _ _
  exact pow_nonneg hw _

/-- The mass of a complete depth-k tree is its weighted recurrence. -/
theorem pathMass_paths (w : ℝ) (k z : ℕ) : pathMass w (paths k z) = weighted w k z :=
  weighted_paths w k z

/-- Split any event at the first bit. Odd branches contribute one factor w. -/
private theorem pathMass_step (w : ℝ) (k z : ℕ) (P : List Bool → Prop)
    [DecidablePred P] :
    pathMass w ((paths (k+1) z).filter P) =
      pathMass w ((paths k (2*z)).filter (fun b => P (false::b))) +
      if legal z then w * pathMass w ((paths k (oddParent z)).filter (fun b => P (true::b))) else 0 := by
  classical
  rw [paths_succ]
  by_cases h : legal z
  · rw [ite_eq_left h,ite_eq_left h,Finset.filter_union]
    have dis : Disjoint (((paths k (2*z)).image (false :: ·)).filter P)
        (((paths k (oddParent z)).image (true :: ·)).filter P) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      simp only [mem_filter,mem_image] at ha hb
      obtain ⟨⟨u,_,rfl⟩,_⟩ := ha
      obtain ⟨⟨v,_,e⟩,_⟩ := hb
      cases e
    unfold pathMass
    rw [Finset.sum_union dis, Finset.filter_image,Finset.filter_image,
      Finset.sum_image (by intro a _ b _ e; simpa using e),
      Finset.sum_image (by intro a _ b _ e; simpa using e)]
    simp [pow_succ, ← mul_sum, mul_comm]
  · rw [ite_eq_right h,ite_eq_right h,union_empty,Finset.filter_image]
    unfold pathMass
    rw [Finset.sum_image (by intro a _ b _ e; simpa using e)]
    simp

/-- A restriction on the first i bits followed by any j-bit continuation
has mass at most the restricted prefix mass times a uniform suffix bound. -/
private theorem prefix_mass {w C : ℝ} (hw : 0 ≤ w)
    (i j z : ℕ) (hz : z%3 ≠ 0) (P : List Bool → Prop) [DecidablePred P]
    (last : ∀ y : ℕ, y%3 ≠ 0 → weighted w j y ≤ C) :
    pathMass w ((paths (i+j) z).filter (fun b => P (b.take i))) ≤
      pathMass w ((paths i z).filter P) * C := by
  classical
  induction i generalizing z P with
  | zero =>
    by_cases hp : P []
    · simpa [paths, pathMass, Finset.filter_singleton, hp, ← weighted_paths] using last z hz
    · simp [paths, pathMass, Finset.filter_singleton, hp]
  | succ i ih =>
    rw [show i+1+j = (i+j)+1 by omega, pathMass_step, pathMass_step]
    have he := ih (2*z) (by omega) (fun b => P (false::b))
    by_cases h : legal z
    · have ho := ih (oddParent z) h.2 (fun b => P (true::b))
      rw [ite_eq_left h,ite_eq_left h]
      simp only [List.take] at he ho ⊢
      have hm := mul_le_mul_of_nonneg_left ho hw
      calc
        _ ≤ _ := add_le_add he hm
        _ = _ := by ring
    · rw [ite_eq_right h,ite_eq_right h]
      simp only [List.take] at he ⊢
      calc
        _ ≤ _ := add_le_add he (le_refl (0 : ℝ))
        _ = _ := by ring

/-- A uniform event bound after i ticks is multiplied by the full prefix mass. -/
private theorem suffix_mass {w B : ℝ} (hw : 0 ≤ w)
    (i j z : ℕ) (hz : z%3 ≠ 0) (P : List Bool → Prop) [DecidablePred P]
    (bound : ∀ y : ℕ, y%3 ≠ 0 → pathMass w ((paths j y).filter P) ≤ B) :
    pathMass w ((paths (i+j) z).filter (fun b => P (b.drop i))) ≤
      weighted w i z * B := by
  classical
  induction i generalizing z with
  | zero => simpa [weighted] using bound z hz
  | succ i ih =>
    rw [show i+1+j = (i+j)+1 by omega, pathMass_step, weighted]
    have he := ih (2*z) (by omega)
    by_cases h : legal z
    · have ho := ih (oddParent z) h.2
      rw [ite_eq_left h,ite_eq_left h]
      simp only [List.drop] at he ho ⊢
      have hm := mul_le_mul_of_nonneg_left ho hw
      calc
        _ ≤ _ := add_le_add he hm
        _ = _ := by ring
    · rw [ite_eq_right h,ite_eq_right h]
      simp only [List.drop] at he ⊢
      calc
        _ ≤ _ := add_le_add he (le_refl (0 : ℝ))
        _ = _ := by ring

/-- A middle-window event is bounded by the product of the three uniform
segment masses. Bounds for later segments apply at every surviving unit. -/
theorem middle_mass {w A B C : ℝ} (hw : 0 ≤ w) (_ha : 0 ≤ A)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (i n j z : ℕ) (hz : z%3 ≠ 0)
    (P : List Bool → Prop) [DecidablePred P]
    (first : weighted w i z ≤ A)
    (middle : ∀ y : ℕ, y%3 ≠ 0 → pathMass w ((paths n y).filter P) ≤ B)
    (last : ∀ y : ℕ, y%3 ≠ 0 → weighted w j y ≤ C) :
    pathMass w ((paths (i+n+j) z).filter (fun b => P ((b.drop i).take n))) ≤ A*B*C := by
  have sub (y : ℕ) (hy : y%3 ≠ 0) :
      pathMass w ((paths (n+j) y).filter (fun b => P (b.take n))) ≤ B*C := by
    calc
      _ ≤ pathMass w ((paths n y).filter P)*C := prefix_mass hw n j y hy P last
      _ ≤ B*C := mul_le_mul_of_nonneg_right (middle y hy) hc
  have h := suffix_mass hw i (n+j) z hz (fun b => P (b.take n)) sub
  have h' := mul_le_mul_of_nonneg_right first (mul_nonneg hb hc)
  calc
    _ ≤ weighted w i z * (B*C) := by simpa [Nat.add_assoc] using h
    _ ≤ A*(B*C) := h'
    _ = A*B*C := by ring

/-- Overlap is counted at most twice on the right. -/
theorem pathMass_union_le {w : ℝ} (hw : 0 ≤ w) (s t : Finset (List Bool)) :
    pathMass w (s ∪ t) ≤ pathMass w s + pathMass w t := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fun b => w^(b.count true))
  have hn : 0 ≤ ∑ b ∈ s ∩ t, w^(b.count true) := by
    exact Finset.sum_nonneg (fun _ _ => pow_nonneg hw _)
  unfold pathMass
  linarith

/-- The mass of a finite union is at most the sum of its members' masses. -/
theorem pathMass_biUnion_le {ι : Type} [DecidableEq ι] {w : ℝ} (hw : 0 ≤ w)
    (s : Finset ι) (f : ι → Finset (List Bool)) :
    pathMass w (s.biUnion f) ≤ ∑ i ∈ s, pathMass w (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [pathMass]
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert ha]
    exact (pathMass_union_le hw _ _).trans (add_le_add (le_refl _) ih)

end Collatz.InverseTree
