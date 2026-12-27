module

public import Interchange.Transfer
public import Interchange.Lifts
public import Interchange.Decoder
public import Interchange.Signed

/-! The word lemmas in §2, including their converses. Only the signed
realization argument extends the starting domain to all of ℤ. Visitors
and lifts in both contact theorems remain positive integers. -/
@[expose] public section
namespace Collatz.Interchange

/-- The positive lifts are exactly one residue class restricted to
positive starts. In particular a smaller representative works as well. -/
theorem lift_class (w : Word) :
    ∃ a : ℕ, ∀ n : ℕ, realizes n w ↔ 0 < n ∧ n ≡ a [MOD 2^w.length] := by
  obtain ⟨a,_,h⟩ := many_all w 0
  refine ⟨a,fun n => ⟨fun r => ⟨r.1,same_residue r h⟩,?_⟩⟩
  rintro ⟨pos,e⟩
  have eq := (e.mul_left (3^w.count true)).add_right (num w)
  rw [← affine h] at eq
  have d := Nat.modEq_zero_iff_dvd.mp (eq.trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  obtain ⟨y,hy⟩ := d
  exact ⟨pos,((affine_iff w n y).mp hy.symm).1⟩

/-- The prescribed run may continue for more ticks. Divisibility is
tested only through the specified length. -/
theorem run_test {n : ℕ} (h : 0 < n) (r : ℕ) :
    realizes n (ones r) ↔ 2^r ∣ n+1 := by
  refine ⟨run_dvd,?_⟩
  rintro ⟨u,e⟩
  have pos : 0 < 3^r*u := by
    have hu : 0 < u := Nat.pos_of_ne_zero (by intro eq; rw [eq,mul_zero] at e; omega)
    positivity
  have eq : 2^r*(3^r*u-1+1) = 3^r*(n+1) := by
    rw [Nat.sub_add_cancel pos,e,mul_left_comm]
  exact ⟨h,by rw [ones_len]; exact ((run_iff n _ r).mp eq).1⟩

/-- Two replacements at the same weight would force the same original
input to have two different records of one length. -/
theorem unique_word {w v : Word} (l : w.length = v.length)
    (p : w.count true = v.count true) (d : shifted w = shifted v) : w = v := by
  obtain ⟨n,_,h⟩ := many_all w 0
  have eq := shifted_affine h
  rw [p,d,l] at eq
  have bits := h.2
  rw [l] at bits
  exact bits.symm.trans ((shifted_iff v n _).mp eq).1

/-- Tick and input parity use Euclidean remainders for negative values.
The numerator of the chosen branch is always even. -/
def signedTick (x : ℤ) := if x % 2 = 0 then x / 2 else (3*x+1)/2

/-- The nonnegative magnitudes of §4 follow precisely the same signed rule. -/
theorem signed_magnitude (a : ℕ) : signedTick (-(a : ℤ)) = -(mag a : ℤ) := by
  unfold signedTick mag
  split_ifs <;> omega

def signedBits : ℕ → ℤ → Word
  | 0, _ => []
  | l+1, x => decide (x % 2 = 1) :: signedBits l (signedTick x)

/-- Integrality of the affine endpoint forces the chronological
parities and the actual endpoint, even for signed reference values. -/
theorem signed_realization (w : Word) (x y : ℤ)
    (e : 2^w.length*y = 3^(w.count true)*x + (num w : ℤ)) :
    signedBits w.length x = w ∧ signedTick^[w.length] x = y := by
  induction w generalizing x with
  | nil =>
    simp [num] at e
    exact ⟨rfl,e.symm⟩
  | cons b w ih =>
    let p : ℤ := 3^w.count true
    have odd : p%2 = 1 := by
      have all (r : ℕ) : (3:ℤ)^r % 2 = 1 := by
        induction r with
        | zero => decide
        | succ r h => rw [pow_succ,Int.mul_emod,h]; decide
      exact all _
    rw [List.length_cons, signedBits, Function.iterate_succ_apply, List.cons.injEq, and_assoc]
    cases b
    · simp only [num, List.length_cons, List.count_cons, Bool.false_eq_true,
        ↓reduceIte, beq_iff_eq, Nat.add_zero, pow_succ, Nat.cast_mul, Nat.cast_ofNat] at e
      have eq : 2*(2^w.length*y) = p*x + 2*(num w : ℤ) := by
        rw [← mul_assoc, mul_comm (2:ℤ)]
        exact e
      have parity : (p*x)%2 = x%2 := by rw [Int.mul_emod,odd]; simp
      have hx : x = 2*signedTick x := by unfold signedTick; split <;> omega
      refine ⟨by simp; omega, ih _ ?_⟩
      rw [hx,mul_left_comm p] at eq
      change _ = p*signedTick x + _
      omega
    · simp only [num, List.length_cons, List.count_cons_self, pow_succ,
        ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at e
      have eq : 2*(2^w.length*y) = p*(3*x+1) + 2*(num w : ℤ) := by
        unfold p
        rw [← mul_assoc, mul_comm (2:ℤ),e]
        ring
      have parity : (p*(3*x+1))%2 = (3*x+1)%2 := by rw [Int.mul_emod,odd]; simp
      have hx : 3*x+1 = 2*signedTick x := by unfold signedTick; split <;> omega
      refine ⟨by simp; omega, ih _ ?_⟩
      rw [hx,mul_left_comm p] at eq
      change _ = p*signedTick x + _
      omega

end Collatz.Interchange
