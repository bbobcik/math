module

public import Interchange.Allowance
public import Interchange.Separation

/-! The length condition q ≥ 2J + 3e covers both estimates in the
signed separation lemma. Here e counts original zeros, f visitor zeros,
and M + e = q + f. Every comparison uses integer powers. -/
@[expose] public section
namespace Collatz.Interchange

theorem cube_bound {e q : ℕ} (h : 3*e ≤ q) :
    3^e*2^q ≤ (3:ℕ)^q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,pow_add, pow_mul,pow_mul,← mul_assoc,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)

theorem power_bound {j e q : ℕ} (h : 2*j+3*e ≤ q) :
    2^(q+j)*2^e ≤ (3:ℕ)^q := by
  rw [← pow_add]
  have sq : ((2:ℕ)^(q+j+e))^2 ≤ (3^q)^2 := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm q,pow_mul 3]
    calc
      _ ≤ (2:ℕ)^(3*q) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  by_contra! hlt
  exact (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)).not_ge sq

theorem square_bound {j e q f m p u y : ℕ} (h : 2*j+3*e ≤ q) (eql : m+e = q+f)
    (hp : p ≤ m) (bound : y+1 ≤ 2^(q+j)*u) :
    (2^f)^2*(y+1)^2 ≤ 8^p*(3^(m-p)*u)^2 := by
  calc
    _ ≤ (2^f)^2*(2^(q+j)*u)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)
    _ = 2^((f+(q+j))*2)*u^2 := by rw [pow_mul,pow_add]; ring
    _ ≤ 2^(3*m)*u^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 8^p*8^(m-p)*u^2 := by
      rw [pow_mul,← pow_add,Nat.add_sub_of_le hp]
      rfl
    _ ≤ 8^p*(3^2)^(m-p)*u^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
    _ = _ := by rw [← pow_mul,Nat.mul_comm 2,pow_mul,mul_pow, mul_assoc]

/-- Cut a visitor after any excess beyond M odds. The signed endpoint
test then has the same comparison term whatever the retained weight. -/
theorem trimmed_match {x l h m q j u C A f e : ℕ}
    (hx : 0 < x) (hc : 0 < C) (cost : odds x l ≤ h+m)
    (cap : 3^h*(x+1) ≤ 2^h*(2^(q+j)*u))
    (long : 2*j+3*e ≤ q) (eql : m+e = q+f)
    (upper : C*(height x l+1) ≤ C*(3^m*u)+A)
    (lower : 3^m*u ≤ height x l+2^f)
    (price : 2^(q+j)*u*A ≤ C*(3^m*u)) :
    height x l+1 = 3^m*u := by
  obtain ⟨i,r,hl,hi,hp,_⟩ := trim cost
  have bound : height x i+1 ≤ 2^(q+j)*u :=
    Nat.le_of_mul_le_mul_left ((allowance hi).trans cap) (by positivity)
  rw [hl,height_add] at upper lower ⊢
  let b := 3^(m-odds (height x i) r)*u
  have eq : 3^m*u = 3^odds (height x i) r*b := by
    dsimp [b]
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hp]
  rw [eq] at upper lower price ⊢
  exact isolate (height_pos hx _) hc upper lower
    ((Nat.mul_le_mul_right _ bound).trans price) (square_bound long eql hp bound)

end Collatz.Interchange
