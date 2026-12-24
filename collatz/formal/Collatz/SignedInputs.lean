module

public import Collatz.ConjectureCProof
import Mathlib.Tactic.Linarith

/-!
# Signed integer preimages and residue counts

Signed trees. The forward map uses exact division on each branch.
The integer residue at precision k+1 determines the pruned tree count,
so the positive-root theorem also controls every negative root.
-/

@[expose] public section
namespace Collatz.InverseTree.Signed
open Real Filter

/-- Each forward tick makes exactly one division by two. -/
def tick (x : ℤ) := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Candidate odd predecessor obtained by solving the one-tick equation over integers. -/
def oddParent (z : ℤ) := (2 * z - 1) / 3

/-- Check divisibility and exclude odd predecessors divisible by three. -/
def legal (z : ℤ) : Prop := z % 3 = 2 ∧ oddParent z % 3 ≠ 0

/-- Compute legality from the residue and the candidate predecessor. -/
instance (z : ℤ) : Decidable (legal z) := by unfold legal; infer_instance

/-- Among signed units the only possible parents are the double and the legal odd parent. -/
theorem predecessors {z x : ℤ} (hz : z % 3 ≠ 0) :
    (x % 3 ≠ 0 ∧ tick x = z) ↔ x = 2 * z ∨ (legal z ∧ x = oddParent z) := by
  unfold tick legal oddParent
  split <;> omega

/-- All surviving starting labels with image z after exactly k ticks. -/
def inputs : ℕ → ℤ → Finset ℤ
  | 0, z => {z}
  | k + 1, z => inputs k (2 * z) ∪ if legal z then inputs k (oddParent z) else ∅

/-- An admissible starting label stays admissible throughout its forward orbit. -/
theorem unit_iterate (k : ℕ) (x : ℤ) (hx : x % 3 ≠ 0) : tick^[k] x % 3 ≠ 0 := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize tick^[k] x = y at *
    unfold tick
    split <;> omega

/-- Membership uses only the starting residue and the forward endpoint. -/
theorem mem_inputs {k : ℕ} {z x : ℤ} (hz : z % 3 ≠ 0) :
    x ∈ inputs k z ↔ x % 3 ≠ 0 ∧ tick^[k] x = z := by
  induction k generalizing z with
  | zero => simp [inputs]; rintro rfl; exact hz
  | succ k ih =>
    rw [inputs, Finset.mem_union, ih (by omega), Function.iterate_succ_apply']
    have step : (x % 3 ≠ 0 ∧ tick (tick^[k] x) = z) ↔
        x % 3 ≠ 0 ∧ (tick^[k] x = 2 * z ∨ legal z ∧ tick^[k] x = oddParent z) := by
      exact and_congr_right fun hx => by
        rw [← predecessors hz, and_iff_right (unit_iterate k x hx)]
    rw [step]
    by_cases h : legal z
    · rw [ite_eq_left h, ih h.2]
      tauto
    · simp [h]

/-- The extra trit is used to compare pruning at the odd successor. -/
theorem branch {k : ℕ} {x : ℤ} {y : ℕ} (h : x ≡ y [ZMOD 3 ^ (k + 2)]) :
    (legal x ↔ InverseTree.legal y) ∧
    (legal x → oddParent x ≡ (InverseTree.oddParent y : ℤ) [ZMOD 3 ^ (k + 1)]) := by
  have a : x % 3 = (y : ℤ) % 3 := h.of_dvd (dvd_pow_self _ (by omega))
  have p (e : x % 3 = 2) :
      oddParent x ≡ (InverseTree.oddParent y : ℤ) [ZMOD 3 ^ (k + 1)] := by
    apply Int.ModEq.mul_left_cancel' (by decide : (3 : ℤ) ≠ 0)
    have l : 3 * oddParent x = 2 * x - 1 := by unfold oddParent; omega
    have r : 3 * (InverseTree.oddParent y : ℤ) = 2 * y - 1 := by unfold InverseTree.oddParent; omega
    rw [l, r, ← pow_succ']
    exact (h.mul_left 2).sub (Int.ModEq.refl 1)
  refine ⟨?_, fun b => p b.1⟩
  unfold legal InverseTree.legal
  by_cases e : x % 3 = 2
  · have u : oddParent x % 3 = (InverseTree.oddParent y : ℤ) % 3 :=
      (p e).of_dvd (dvd_pow_self _ (by omega))
    omega
  omega

/-- Compare the two subtrees recursively, using disjointness of their
forward preimages at equal depth. -/
theorem card {k : ℕ} {x : ℤ} {y : ℕ} (hx : x % 3 ≠ 0)
    (h : x ≡ y [ZMOD 3 ^ (k + 1)]) : (inputs k x).card = leaves k y := by
  induction k generalizing x y with
  | zero => simp [inputs, leaves]
  | succ k ih =>
    have hd : (2 * x) % 3 ≠ 0 := by omega
    have e : 2 * x ≡ (↑(2 * y : ℕ) : ℤ) [ZMOD 3 ^ (k + 1)] := by
      push_cast
      exact (h.mul_left 2).of_dvd (pow_dvd_pow _ (by omega))
    obtain ⟨same, parent⟩ := branch h
    rw [inputs, leaves]
    by_cases b : legal x
    · have dis : Disjoint (inputs k (2 * x)) (inputs k (oddParent x)) := by
        apply Finset.disjoint_left.mpr
        intro a he ho
        have eq := ((mem_inputs hd).mp he).2.symm.trans ((mem_inputs b.2).mp ho).2
        unfold oddParent at eq
        have := b.1
        omega
      rw [ite_eq_left b, ite_eq_left (same.mp b), Finset.card_union_of_disjoint dis,
        ih hd e, ih b.2 (parent b)]
    simp [b, mt same.mpr b, ih hd e]

/-- Every signed root has a nonnegative representative at each depth. -/
theorem representative (k : ℕ) (x : ℤ) (hx : x % 3 ≠ 0) :
    ∃ z : Root, (inputs k x).card = leaves k z.val := by
  -- Take the integer remainder first so negative roots keep their residue.
  let y := (x % 3 ^ (k + 1)).toNat
  have e : x ≡ (y : ℤ) [ZMOD 3 ^ (k + 1)] := by
    unfold y Int.ModEq
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), Int.emod_emod]
  have low : x % 3 = (y : ℤ) % 3 := e.of_dvd (dvd_pow_self _ (by omega))
  exact ⟨⟨y, by omega⟩, card hx e⟩

/-- One threshold works simultaneously for positive and negative roots. -/
theorem uniform :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ x : ℤ, x % 3 ≠ 0 →
      |log (inputs k x).card / k - log (4 / 3)| ≤ ε := by
  intro ε h
  filter_upwards [conjectureC ε h] with k bound x hx
  obtain ⟨z, e⟩ := representative k x hx
  rw [e]
  exact bound z

-- A negative fixed point also counts on a return.
example : inputs 1 (-1) = {-2, -1} := by decide

end Collatz.InverseTree.Signed
