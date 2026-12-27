module

public import Interchange.HighShift
public import Interchange.AtCut
public import Interchange.ExampleHeights

/-! Compare the whole block of 921 inputs opposite the final run.
If the incoming suffix omitted f odd departures, scaling the target by
3^d gives a comparison at the earlier cut with exponent k = d+f. -/
@[expose] public section
namespace Collatz.Interchange.Example

set_option exponentiation.threshold 2048

theorem front_high {n : ℕ} (a : realizes n front) : n < height n 994 := by
  have e : 2^front.length*1 < (3:ℕ)^front.count true := by
    rw [lengths.1,lengths.2.1]; decide +kernel
  have h := endpoint_gain a e
  rw [lengths.1,one_mul] at h
  exact h

private theorem duration {x s n q : ℕ} (hx : x < n) (h : height n q ≤ height x s)
    (a : realizes n (ones q)) : q ≤ s := by
  by_contra! e
  have lo := Nat.mul_le_mul_left (2^q) (Nat.succ_le_succ h)
  have hi := allowance ((odds_le x s).trans e.le)
  rw [run_eq a] at lo
  exact (Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ hx) (by positivity)).not_ge (lo.trans hi)

/-- Pull the scaled endpoint back over exactly q visitor ticks.
The shifted numerator of that word lies between zero and the offset
obtained by taking its even ticks first. -/
theorem pull {y n d q : ℕ} (a : realizes n (ones q))
    (endpt : height y q+1 = 3^d*(height n q+1)) :
    ∃ k b : ℕ, k + odds y q = d+q ∧
      y+b = 3^k*(n+34) ∧ 1+33*3^k ≤ b ∧ b ≤ 33*3^k+2^k := by
  let v := InverseTree.forwardBits q y
  have len : v.length = q := InverseTree.forwardBits_length _ _
  let f := v.count false
  let p := v.count true
  let k := d+f
  have eq : p+f = q := (bit_counts v).trans len
  have ex : p+k = d+q := by omega
  have h : 3^p*(y+1)+shifted v = 3^p*(3^k*(n+1)) := by
    have e := (shifted_iff v y (height y q)).mpr (by rw [len]; exact ⟨rfl,rfl⟩)
    rw [len,endpt,mul_left_comm,run_eq a,← mul_assoc,← pow_add,← ex,pow_add,mul_assoc] at e
    exact e.symm
  have low : y+1 ≤ 3^k*(n+1) :=
    Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans h.le) (by positivity)
  have high : 3^k*(n+1) ≤ y+2^k := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 3^p by positivity)
    rw [← h,mul_add,mul_one,mul_add]
    have hb : shifted v + 3^p ≤ 3^p*2^k :=
      (offset_bound v).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (show v.count false ≤ k by dsimp [k,f]; omega)))
    omega
  have sub : 3^k*(n+34) = 3^k*(n+1)+33*3^k := by ring
  refine ⟨k,3^k*(n+34)-y,by change k+p = _; omega,?_,by omega,by omega⟩
  omega

private theorem ceiling {x y n k l : ℕ} (sm : x < n) (big : n < y)
    (h : 3^k*y ≤ height x l) (cost : odds x l ≤ 634+k) : k ≤ 400 := by
  have e := allowance cost
  have hi : 2^(634+k)*(3^k*n) ≤ 3^(634+k)*n := by
    exact (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ big.le).trans (h.trans
      (Nat.le_succ _)))).trans (e.trans (Nat.mul_le_mul_left _ sm))
  have pos : 0 < n := Nat.zero_lt_of_lt sm
  rw [mul_left_comm,pow_add 3,mul_comm (3^634), mul_assoc (3^k)] at hi
  have le := Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left hi (by positivity)) pos
  by_contra! hgt
  have upper : (3:ℕ)^634 < 2^(634+400) := by decide +kernel
  exact upper.not_ge ((Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hgt.le _)).trans le)

theorem no_low {n x l d : ℕ} (a : realizes n front) (r : realizes (height n 994) (ones 921))
    (hx : 0 < x) (sm : x < n) (endpt : height x l+1 = 3^d*(height n 1915+1))
    (cost : odds x l ≤ 1555+d) : False := by
  have high := front_high a
  change height x l+1 = 3^d*(height n (994+921)+1) at endpt
  rw [height_add] at endpt
  have low : height (height n 994) 921 ≤ height x l := by
    exact Nat.le_of_succ_le_succ ((Nat.le_mul_of_pos_left _ (by positivity)).trans endpt.ge)
  have dur := duration (sm.trans high) low r
  let i := l-921
  have e : l = i+921 := by omega
  rw [e,height_add] at endpt
  rw [e,odds_add] at cost
  obtain ⟨k,b,eq,hb,lo,hi⟩ := pull r endpt
  have charged : odds x i ≤ 634+k := by clear * - eq cost; omega
  by_cases z : k = 0
  · subst k
    have one : b = 34 := by clear * - lo hi; omega
    rw [one,pow_zero,one_mul] at hb
    exact no_front a hx sm (Nat.add_right_cancel hb) charged
  · have cmp : 3^k*height n 994 ≤ height x i := by
      rw [mul_add,mul_comm _ 34] at hb
      have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) k
      clear * - hb hi this
      omega
    exact no_scaled a hx sm (Nat.pos_of_ne_zero z) (ceiling sm high cmp charged) lo hi hb charged

end Collatz.Interchange.Example
