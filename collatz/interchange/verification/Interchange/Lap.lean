module

public import Interchange.ExampleWords

/-! The reference value −34 follows the repeated eleven bits back to
itself. We use its positive displacement as a coordinate, so this part
only involves natural numbers. -/
@[expose] public section
namespace Collatz.Interchange.Example

set_option exponentiation.threshold 2048

theorem one_lap {x : ℕ} (a : realizes x lap) :
    2048*(height x 11+34) = 2187*(x+34) := by
  have h := affine a
  rw [show lap.length = 11 by decide, show lap.count true = 7 by decide,
      show num lap = 4726 by decide] at h
  omega

theorem laps {x k : ℕ} (a : realizes x (repeated k lap)) :
    2048^k*(height x (11*k)+34) = 2187^k*(x+34) := by
  induction k generalizing x with
  | zero => simp [height]
  | succ k ih =>
    change realizes x (lap ++ repeated k lap) at a
    obtain ⟨hl,hr⟩ := split_word.mp a
    rw [show lap.length = 11 by decide] at hr
    rw [Nat.mul_succ 11 k, Nat.add_comm (11*k), height_add, pow_succ', pow_succ,
        mul_assoc, ih hr, mul_left_comm, one_lap hl, mul_assoc]

theorem frame {n : ℕ} (a : realizes n front) :
    16*(height n 4+1) = 81*(n+1) ∧
    2^990*(height n 994+34) = 3^630*(height n 4+34) ∧
    2^990 ∣ height n 4+34 := by
  obtain ⟨h,r⟩ := split_word.mp a
  rw [ones_len] at r
  have eq := laps r
  rw [← height_add] at eq
  have e : 2^990*(height n 994+34) = 3^630*(height n 4+34) := by
    rw [show (2:ℕ)^990 = 2048^90 by decide +kernel,
      show (3:ℕ)^630 = 2187^90 by decide +kernel]
    exact eq
  exact ⟨run_eq h,e,((show Nat.Coprime 2 3 by decide).pow 990 630).dvd_of_dvd_mul_left
    ⟨_,e.symm⟩⟩

private theorem budget {n x f : ℕ} (a : 16*(x+1) = 81*(n+1)) (b : f+34 < 400*(x+34))
    (c : 1000000 ≤ f+1) : 1 < n ∧ 3*(f+1) < 8192*n := by omega

/-- Only the first 921 odd inputs of the long run are used. Their
divisibility rules out small original starts. This gives room for the
visitor and its first successor under the same threshold. -/
theorem room {n : ℕ} {w : Word} (h : realizes n (record w)) :
    1 < n ∧ 2^921 ≤ height n 994 + 1 ∧ 3*(height n 994+1) < 8192*n := by
  obtain ⟨a,r⟩ := split h
  obtain ⟨u,v,_⟩ := frame a
  have large := Nat.le_of_dvd (Nat.succ_pos _) (run_dvd (split_word.mp r).1)
  have he : 3^630 < 400*(2:ℕ)^990 := by decide +kernel
  have hs : height n 994 + 34 < 400*(height n 4+34) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^990)
    rw [v, ← mul_assoc, mul_comm (2^990)]
    exact Nat.mul_lt_mul_of_pos_right he (Nat.succ_pos _)
  have size := le_trans (show 1000000 ≤ (2:ℕ)^921 by decide +kernel) large
  have hb := budget u hs size
  exact ⟨hb.1,large,hb.2⟩

end Collatz.Interchange.Example
