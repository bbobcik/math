module

public import Triples.GridInterval
import Mathlib.Tactic.Ring

/-!
# Phase of a signed bin (Appendix A)

At height H the phase b satisfies b·2^H ≡ −a modulo q, with a
signed. The allowed phase sets are invariant under halving. We use
the same definition even at the destination of the last large edge
when that destination is below the grid cutoff.
-/

@[expose] public section
namespace Collatz.Triples.Grid

/-- Restore the sign of the grid before forming the congruence for a binary word. -/
def signed (d : Grid) (a : ℕ) : ℤ := if d.negative then -(a : ℤ) else a

/-- Every grid has a positive denominator, so reduction gives a bounded
representative. -/
theorem q_pos (d : Grid) : 0 < d.q := by cases d <;> decide

/-- The denominator is odd. Halving a residue therefore has a unique meaning modulo q.
-/
theorem coprime (d : Grid) : d.q.Coprime 2 := by cases d <;> decide

/-- At height zero use the least nonnegative representative. -/
def initial (d : Grid) (a : ℕ) := (-(d.signed a)%d.q).toNat

/-- This table test ties the magnitude masks to the phase lists. -/
theorem initial_mem {d : Grid} {a : ℕ} (h : d.admits a = true) :
    d.initial a ∈ d.residues := by
  have check : ∀ i : Fin d.q, d.admits i = true → d.initial i ∈ d.residues := by
    cases d <;> decide +kernel
  have eq : d.initial a = d.initial (a%d.q) := by
    unfold initial signed
    have e : (a : ℤ) ≡ (↑(a%d.q) : ℤ) [ZMOD d.q] := Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _).symm
    split
    · rw [neg_neg,neg_neg]; exact congrArg Int.toNat e
    · exact congrArg Int.toNat e.neg
  rw [eq]
  apply check ⟨_,Nat.mod_lt _ d.q_pos⟩
  simpa only [admits,Nat.mod_mod] using h

/-- Multiplication by the inverse of two on the finite phase set. -/
def halve (d : Grid) (b : ℕ) := b*((d.q+1)/2)%d.q

/-- Modular halving preserves the listed phases. Negative grids exclude phase zero,
which would place the representative on the wrong side of an endpoint. -/
theorem phase_facts {d : Grid} {b : ℕ} (h : b ∈ d.residues) :
    b < d.q ∧ (d.negative = true → 0 < b) ∧ d.halve b ∈ d.residues ∧
    (2 : ℤ)*(d.halve b : ℤ) ≡ b [ZMOD d.q] := by
  have check : d.residues.all (fun v => decide
      (v < d.q ∧ (d.negative = true → 0 < v) ∧ d.halve v ∈ d.residues ∧
      (2 : ℤ)*(d.halve v : ℤ) ≡ v [ZMOD d.q])) = true := by
    cases d <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check _ h)

/-- Starting from the opposite of the signed magnitude, halve modulo q once for each
bit of precision. -/
def phase (d : Grid) (a : ℕ) : ℕ → ℕ
  | 0 => d.initial a
  | h+1 => d.halve (d.phase a h)

/-- After H halvings the phase still belongs to the table and multiplication by 2^H
recovers the initial residue. -/
theorem phase_spec {d : Grid} {a : ℕ} (h : d.admits a = true) (H : ℕ) :
    d.phase a H ∈ d.residues ∧
    (2 : ℤ)^H*(d.phase a H : ℤ) ≡ -d.signed a [ZMOD d.q] := by
  induction H with
  | zero =>
    refine ⟨initial_mem h,?_⟩
    have pos := d.q_pos
    rw [phase,initial,pow_zero,one_mul,Int.toNat_of_nonneg
      (Int.emod_nonneg _ (by positivity))]
    exact Int.emod_emod _ _
  | succ H ih =>
    obtain ⟨_,_,mem,eq⟩ := phase_facts ih.1
    rw [phase,pow_succ,mul_assoc]
    exact ⟨mem,(eq.mul_left _).trans ih.2⟩

/-- Scaling by two or four to renormalize the next magnitude also
divides the tripled phase by that same factor. -/
theorem destination_spec {d : Grid} {b f : ℕ} (h : b ∈ d.residues)
    (factor : f = 2 ∨ f = 4) :
    d.destination b f ∈ d.residues ∧
    (f : ℤ)*(d.destination b f : ℤ) ≡ 3*b [ZMOD d.q] := by
  have check : d.residues.all (fun v => decide
      (d.destination v f ∈ d.residues ∧
        (f : ℤ)*(d.destination v f : ℤ) ≡ 3*v [ZMOD d.q])) = true := by
    rcases factor with rfl | rfl <;> cases d <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check _ h)

/-- Cancel the power of two in any phase equation. -/
theorem cancel_phase {d : Grid} {a b : ℕ} {n : ℕ}
    (eq : (2 : ℤ)^n*(a : ℤ) ≡ 2^n*(b : ℤ) [ZMOD d.q])
    (ha : a ∈ d.residues) (hb : b ∈ d.residues) : a = b := by
  have nat : 2^n*a ≡ 2^n*b [MOD d.q] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    exact eq
  exact (Nat.ModEq.cancel_left_of_coprime (d.coprime.pow_right n).gcd_eq_one nat).eq_of_lt_of_lt
    (phase_facts ha).1 (phase_facts hb).1

end Collatz.Triples.Grid
