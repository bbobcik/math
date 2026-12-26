module

public import Triples.Sieve
public import Triples.Observation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ten consecutive bits of an aligned odd path (Sections 4 and 6)

Columns are numbered from the least significant bit of the aligned
integer. The cell at b occupies bits b through b+9. Its three highest
bits constitute a charged triple precisely when the index is at least
896. Going left in the column number doubles the associated fraction.
Going forward in time triples it, provided the destination cut lies
strictly above the removed bits.
-/

@[expose] public section
namespace Collatz.Triples
open Sieve

/-- Aligned column zero is fixed at the start of the observed segment. -/
def aligned (x s : ℕ → ℕ) (i : ℕ) := 2^(s i) * x i

/-- The extra term in each aligned step is strictly smaller than the
unit of the destination row. -/
structure Diagram (x s : ℕ → ℕ) (T : ℕ) : Prop where
  odd : ∀ i ≤ T, x i % 2 = 1
  mono : ∀ i j, i ≤ j → j ≤ T → s i ≤ s j
  rise : ∀ i < T, s i < s (i+1)
  step : ∀ i < T, aligned x s (i+1) = 3*aligned x s i + 2^(s i)

/-- A ten-bit index, with b the column of its low bit. -/
def cell (z b : ℕ) := z / 2^b % 1024

/-- Removing the alignment zeros translates the column exactly. -/
theorem unalign (x s : ℕ → ℕ) (i b : ℕ) (h : s i ≤ b) :
    aligned x s i / 2^b = x i / 2^(b-s i) := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le h
  rw [e,Nat.add_sub_cancel_left,aligned,pow_add,Nat.mul_div_mul_left _ _ (by positivity)]

/-- A forbidden cell corresponds to one particular start of 111. -/
theorem cell_hit (z b : ℕ) : 896 ≤ cell z b ↔ hit z (b+7) = true := by
  simp only [cell,hit,Bool.and_eq_true,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  rw [show b+7+1 = b+8 by omega,show b+7+1+1 = b+9 by omega]
  simp only [pow_add,← Nat.div_div_eq_div_mul]
  norm_num
  omega

/-- Successive overlapping cells. -/
theorem horizontal (z b : ℕ) : Edge 2 (cell z (b+1)) (cell z b) := by
  unfold cell
  rw [pow_succ,← Nat.div_div_eq_div_mul]
  exact ⟨by omega,z/2^b%2,by omega,by omega⟩

/-- At the destination, the discarded bits contain its odd unit.
Consequently subtracting the smaller source unit cannot borrow from
the ten-bit cell. -/
theorem Diagram.no_borrow {x s : ℕ → ℕ} {T i b : ℕ} (p : Diagram x s T)
    (time : i < T) (room : s (i+1) < b) :
    aligned x s (i+1) / 2^b = 3*aligned x s i / 2^b := by
  have pos : 0 < (2 : ℕ)^b := by positivity
  have eq := p.step i time
  apply Nat.le_antisymm _ (Nat.div_le_div_right (eq.symm ▸ Nat.le_add_right _ _ : 3*aligned x s i ≤ aligned x s (i+1)))
  rw [Nat.le_div_iff_mul_le pos]
  have low := Nat.div_mul_le_self (aligned x s (i+1)) (2^b)
  let q := aligned x s (i+1) / 2^b
  have factor : ∃ a, q*2^b = 2^(s (i+1))*(2*a) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le room
    exact ⟨q*2^k, by rw [hk,pow_add,pow_succ]; ring⟩
  obtain ⟨a,ha⟩ := factor
  change q*2^b ≤ _ at low ⊢
  rw [ha] at low ⊢
  unfold aligned at low
  have le := Nat.le_of_mul_le_mul_left low (by positivity)
  have odd := p.odd (i+1) time
  have bound := Nat.mul_le_mul_left (2^(s (i+1))) (show 2*a+1 ≤ x (i+1) by omega)
  rw [Nat.mul_add,Nat.mul_one] at bound
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (p.rise i time).le
  unfold aligned at eq ⊢
  omega

/-- The quotient of a tripled integer has a carry in {0,1,2}. -/
theorem vertical_raw (z b : ℕ) : Edge 3 (cell z b) (cell (3*z) b) := by
  have pos : 0 < (2 : ℕ)^b := by positivity
  have lo : 3*(z/2^b) ≤ 3*z/2^b := by
    rw [Nat.le_div_iff_mul_le pos,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have hi : 3*z/2^b < 3*(z/2^b)+3 := by
    rw [Nat.div_lt_iff_lt_mul pos,show 3*(z/2^b)+3 = 3*(z/2^b+1) by omega,Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _))
      (by decide)
  unfold cell
  exact ⟨by omega,3*z/2^b-3*(z/2^b),by omega,by omega⟩

/-- The vertical graph applies unchanged even with the added one. -/
theorem Diagram.vertical {x s : ℕ → ℕ} {T i b : ℕ} (p : Diagram x s T)
    (time : i < T) (room : s (i+1) < b) :
    Edge 3 (cell (aligned x s i) b) (cell (aligned x s (i+1)) b) := by
  unfold cell
  rw [p.no_borrow time room]
  exact vertical_raw _ _

end Collatz.Triples
