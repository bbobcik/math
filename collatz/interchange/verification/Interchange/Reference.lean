module

public import Interchange.Score

/-! Transfer from a positive visitor to a negative reference trajectory.
The comparison uses an actual dyadic displacement. It does not assume
that the visitor length agrees with the number of repeated blocks. -/
@[expose] public section
namespace Collatz.Interchange.Example

/-- After trimming we have p ≤ m. Shift the input by 2^l 3^(m-p) u.
If the resulting input were nonnegative, the ordinary affine formula
would rule out a positive terminal displacement b. -/
theorem reference {y l m b u : ℕ} (hy : 0 < y) (hb : 0 < b)
    (hp : odds y l ≤ m) (he : height y l + b = 3^m*u) :
    ∃ a : ℕ, 0 < a ∧ y+a = 2^l*(3^(m-odds y l)*u) ∧ mag^[l] a = b := by
  let d := 3^(m-odds y l)*u
  have eq : 3^odds y l*d = 3^m*u := by
    dsimp [d]
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hp]
  have lt : y < 2^l*d := by
    let w := InverseTree.forwardBits l y
    have len : w.length = l := InverseTree.forwardBits_length _ _
    have h := affine (n := y) (w := w) ⟨hy,by rw [len]⟩
    rw [len] at h
    apply Nat.lt_of_mul_lt_mul_left (a := 3^odds y l)
    rw [mul_left_comm,eq,← he,mul_add,h]
    have pos : 0 < 2^l*b := by positivity
    change 3^w.count true*y < _
    omega
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_lt lt
  have sub : y+(a+1) = 2^l*d := by omega
  have h := (subtract_path (a := a+1) (Nat.succ_pos a) sub).1
  rw [eq,← he] at h
  exact ⟨a+1,Nat.succ_pos _,sub,Nat.add_left_cancel h⟩

/-- Replace p by the full allowance m, charging each missing odd tick
to the corresponding factor of three in the input displacement. -/
theorem inflate {p m K E l a b : ℕ} (hp : p ≤ m) (h : 2^E ≤ (3:ℕ)^K)
    (g : (2^E)^p*a ≤ (2^K)^l*b) :
    (2^E)^m*a ≤ (2^l*3^(m-p))^K*b := by
  have r := Nat.mul_le_mul g (Nat.pow_le_pow_left h (m-p))
  rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hp,mul_right_comm _ b,
    ← pow_mul 2 K, Nat.mul_comm K, pow_mul,
    ← pow_mul 3 K, Nat.mul_comm K, pow_mul,← mul_pow] at r
  exact r

set_option exponentiation.threshold 2048 in
/-- Measure the input displacement in units of the dyadic period.
The two inequalities give the half-period minimum and the bound on
the starting magnitude in the same units. -/
theorem half {a y u l : ℕ} (e : y+a = 2^l*(3^(630-odds y l)*u))
    (p : odds y l ≤ 630) (hit : mag^[l] a = 34) :
    let L := 2^l * 3^(630-odds y l)
    2^990 ≤ 2*L ∧ 2^990*a ≤ 35*L := by
  intro L
  obtain ⟨h,g⟩ := score_path e hit
  obtain ⟨h₁,h₂⟩ := score_lower h
  have v := inflate p (by decide : 2^11 ≤ (3:ℕ)^7) g
  rw [show ((2:ℕ)^11)^630 = (2^990)^7 by rw [← pow_mul,← pow_mul]] at v
  change (2^990)^7*score a ≤ L^7*(128*35^7) at v
  constructor
  · have le := (Nat.mul_le_mul_left _ h₁).trans v
    rw [← mul_assoc, mul_comm (L^7) 128,show 128 = (2:ℕ)^7 by decide, ← mul_pow 2 L] at le
    have sq := Nat.le_of_mul_le_mul_right le (by positivity)
    by_contra! hlt
    exact (Nat.pow_lt_pow_left hlt (by decide : 7 ≠ 0)).not_ge sq
  · have le := (Nat.mul_le_mul_left _ h₂).trans v
    rw [mul_left_comm _ 128, mul_left_comm (L^7) 128, ← mul_pow,← mul_pow,mul_comm L 35] at le
    have sq := Nat.le_of_mul_le_mul_left le (by decide)
    by_contra! hlt
    exact (Nat.pow_lt_pow_left hlt (by decide : 7 ≠ 0)).not_ge sq

end Collatz.Interchange.Example
