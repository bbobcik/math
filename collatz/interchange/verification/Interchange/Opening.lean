module

public import Interchange.Decisions

/-! A match at the end of the opening prescribes the visitor's
next 990 parities. The four possible positive excesses require only
four representatives. Their translates cover the whole residue class. -/
@[expose] public section
namespace Collatz.Interchange.Example

set_option exponentiation.threshold 2048

def residue (b c : ℕ) := (2^990*c-33)/3^b-1

def Row (b c r : ℕ) : Prop :=
  r < 2^990 ∧ 3^b*(r+1)+33 = 2^990*c ∧
  3^odds r 990*c ≤ 3^b*(height r 990+1)

instance (b c r : ℕ) : Decidable (Row b c r) := by unfold Row; infer_instance

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem rows_opening :
    Row 1 3 (residue 1 3) ∧ Row 2 6 (residue 2 6) ∧
    Row 3 6 (residue 3 6) ∧ Row 4 33 (residue 4 33) := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
/-- Exact weights of the four parity records in the opening table. -/
theorem opening_weights :
    odds (residue 1 3) 990 = 986 ∧ odds (residue 2 6) 990 = 987 ∧
    odds (residue 3 6) 990 = 2 ∧ odds (residue 4 33) 990 = 3 := by decide +kernel

/-- Two such equations determine the same residue modulo 2^990. The
condition on the chosen representative makes the translation nonnegative. -/
private theorem difference {x y u v b : ℕ}
    (a : 3^b*(x+1)+33 = 2^990*u) (e : 3^b*(y+1)+33 = 2^990*v)
    : 2^990 ∣ x-y := by
  apply ((show Nat.Coprime 2 3 by decide).pow 990 b).dvd_of_dvd_mul_left
  use u-v
  rw [Nat.mul_sub,Nat.mul_sub,← a,← e,mul_add,mul_add,mul_one]
  omega

private theorem from_row {b c r y u : ℕ} (a : Row b c r)
    (h : 3^b*(y+1)+33 = 2^990*u) :
    3^odds y 990*u ≤ 3^b*(height y 990+1) := by
  obtain ⟨smallR,eq,bound⟩ := a
  have le : r ≤ y := by
    by_contra! hlt
    have low := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (difference eq h)
    exact (Nat.not_lt_of_le (low.trans (Nat.sub_le _ _))) smallR
  obtain ⟨d,hd⟩ := difference h eq
  have trans : y = r+2^990*d := (Nat.add_sub_of_le le).symm.trans (by rw [hd])
  have scaled : u = c+3^b*d := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^990 by positivity)
    rw [← h,trans,mul_add (2^990),← eq]
    ring
  obtain ⟨bits,ht⟩ := translate r 990 d
  have cost : odds (r+2^990*d) 990 = odds r 990 := by unfold odds; rw [bits]
  rw [trans,scaled,cost,ht,add_right_comm (height _ _),mul_add,mul_add (3^b),
      mul_left_comm (3^b) (3^odds r 990)]
  exact Nat.add_le_add_right bound _

theorem barrier {b y u : ℕ} (lo : 0 < b) (hi : b ≤ 4)
    (h : 3^b*(y+1)+33 = 2^990*u) :
    3^odds y 990*u ≤ 3^b*(height y 990+1) := by
  obtain ⟨a₁,a₂,a₃,a₄⟩ := rows_opening
  interval_cases b
  · exact from_row a₁ h
  · exact from_row a₂ h
  · exact from_row a₃ h
  · exact from_row a₄ h

end Collatz.Interchange.Example
