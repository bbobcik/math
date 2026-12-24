module

public import Collatz.PeriodicTransfer
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Averaging over the next ternary digit commutes with the even and odd
inverse transfers. The odd transfer needs one additional input trit. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree

/-- Average the three lifts of a class modulo 3^n. -/
def down (n : ℕ) (f : ℕ → ℝ) (z : ℕ) :=
  (f z + f (z+3^n) + f (z+2*3^n))/3

/-- Averaging one extra digit produces a vector of the lower precision. -/
theorem down_digits {n : ℕ} {f : ℕ → ℝ} (h : OnDigits (n+1) f) :
    OnDigits n (down n f) := by
  have per : Function.Periodic (down n f) (3^n) := by
    intro z
    unfold down
    have e : f (z+3^n+2*3^n) = f z := by
      rw [show z+3^n+2*3^n = z+1*3^(n+1) by rw [pow_succ]; ring]
      exact h.shift z 1
    rw [e]
    congr 1
    ring_nf
  intro x y he
  exact (per.map_mod_nat x).symm.trans ((congrArg (down n f) he).trans (per.map_mod_nat y))

/-- Doubling permutes the three lifts, since its third lift wraps around. -/
theorem down_double {n : ℕ} {f : ℕ → ℝ} (h : OnDigits (n+1) f) (z : ℕ) :
    down n (fun x => f (2*x)) z = down n f (2*z) := by
  unfold down
  dsimp only
  have e : f (2*(z+2*3^n)) = f (2*z+3^n) := by
    rw [show 2*(z+2*3^n) = (2*z+3^n)+1*3^(n+1) by rw [pow_succ]; ring]
    exact h.shift _ 1
  rw [e,show 2*(z+3^n) = 2*z+2*3^n by ring]
  ring

/-- Averaging before or after an odd inverse gives the same lower vector. -/
theorem down_pull {n : ℕ} {f : ℕ → ℝ} (h : OnDigits (n+1) f) (z : ℕ) :
    down (n+1) (oddPull f) z = oddPull (down n f) z := by
  have div3 : 3 ∣ 3^(n+1) := dvd_pow_self 3 (by omega)
  have r1 : (z+3^(n+1))%3 = z%3 := by omega
  have r2 : (z+2*3^(n+1))%3 = z%3 := by omega
  by_cases hz : z%3=2
  · have e1 : oddParent (z+3^(n+1)) = oddParent z+2*3^n := by
      unfold oddParent
      rw [pow_succ 3 n]
      omega
    have e2 : oddParent (z+2*3^(n+1)) = oddParent z+4*3^n := by
      unfold oddParent
      rw [pow_succ 3 n]
      omega
    unfold down oddPull
    rw [ite_eq_left hz,ite_eq_left (r1.trans hz),ite_eq_left (r2.trans hz),ite_eq_left hz,e1,e2]
    have e : f (oddParent z+4*3^n) = f (oddParent z+3^n) := by
      rw [show oddParent z+4*3^n = (oddParent z+3^n)+1*3^(n+1) by rw [pow_succ]; ring]
      exact h.shift _ 1
    rw [e]
    ring
  · unfold down oddPull
    rw [ite_eq_right hz,ite_eq_right (by simpa [r1] using hz),
      ite_eq_right (by simpa [r2] using hz),ite_eq_right hz]
    ring

/-- At precision zero the unique supported trit contributes one third. -/
theorem down_pull_zero {f : ℕ → ℝ} (h : OnDigits 0 f) (z : ℕ) :
    down 0 (oddPull f) z = f z / 3 := by
  have constant (x : ℕ) : f x = f z := h (by simp [Nat.ModEq,Nat.mod_one])
  have cases : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases cases with a|a|a
  · have b : (z+1)%3 ≠ 2 := by omega
    have c : (z+2)%3 = 2 := by omega
    simp [down,oddPull,a,b,c,constant]
  · have b : (z+1)%3 = 2 := by omega
    have c : (z+2)%3 ≠ 2 := by omega
    simp [down,oddPull,a,b,c,constant]
  · have b : (z+1)%3 ≠ 2 := by omega
    have c : (z+2)%3 ≠ 2 := by omega
    simp [down,oddPull,a,b,c,constant]

end Collatz.InverseTree
