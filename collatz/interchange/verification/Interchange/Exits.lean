module

public import Interchange.Through
public import Interchange.Adjacent

/-! The two independent obstructions to a positive shift. An exit
with every 01 first is too cheap. An exit that would give a
nondecreasing final multiplier is also too cheap. -/
@[expose] public section
namespace Collatz.Interchange

/-- Each of the two allowed pieces preserves the interval [0,2]. -/
theorem tail_ceiling {w : Word} (h : tailWord w) :
    num w + 2*3^w.count true ≤ 2*2^w.length := by
  refine tail_induction
    (P := fun w => num w + 2*3^w.count true ≤ 2*2^w.length) ?_ ?_ ?_ h
  · decide
  · intro w _ ih
    simp [num,pow_succ]
    omega
  · intro w _ ih
    simp [num,pow_succ]
    omega

/-- Trailing zeros do not increase the ordinary numerator. -/
theorem sorted_num (r z : ℕ) :
    num (repeated r [false,true] ++ zeros z) + 2*3^r = 2*4^r ∧
    (repeated r [false,true] ++ zeros z).count true = r := by
  induction r with
  | zero => simp [repeated]
  | succ r ih =>
    change num (false::true::(repeated r [false,true] ++ zeros z)) + _ = _ ∧
      (false::true::(repeated r [false,true] ++ zeros z)).count true = r+1
    simp [num,ih.2,pow_succ]
    omega

theorem slope_bound (w : Word) : 2^w.length ≤ 2^w.count false * 3^w.count true := by
  rw [← bit_counts,add_comm,pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)

theorem ordinary_bound (w : Word) : num w ≤ 2^w.count false * 3^w.count true := by
  have a := offset_bound w
  rw [mul_comm] at a
  rw [shift_identity] at a
  exact (Nat.le_add_right _ _).trans a

/-- With c earlier zeros, either obstruction can be checked by
bounding the ordinary offset of the entire final return by seven. -/
theorem cheap {B w : Word} (g : ℕ)
    (bound : 2^(g+1)*num w ≤ 5*3^w.count true*3^g)
    {d : ℤ} (h : d ∈ shifts (crest (2*(B.count false+5)) ++ B ++ crest g ++ w)) :
    d ≤ 0 := by
  rw [List.append_assoc,List.append_assoc] at h
  apply no_rise_shift _ h
  have low : num (crest g ++ w) ≤ 7 * 3^(crest g ++ w).count true := by
    rw [num_append,List.count_append,crest_length,crest_weight,pow_add 3]
    have cm := Nat.mul_le_mul_left (3^w.count true)
      (show num (crest g) ≤ 2*3^g by have := num_crest g; omega)
    nlinarith only [cm,bound]
  rw [List.count_append,pow_add 3,num_append]
  have z := Nat.mul_le_mul_left (3^(crest g ++ w).count true) (ordinary_bound B)
  have y := Nat.mul_le_mul_left (2^B.length) low
  have t := Nat.mul_le_mul_right (7*3^(crest g ++ w).count true) (slope_bound B)
  nlinarith only [z,y,t]

theorem must_fall {B w : Word} {g : ℕ} (hw : tailWord w)
    {d : ℤ} (hd : 0 < d)
    (h : d ∈ shifts (crest (2*(B.count false+5)) ++ B ++ crest g ++ w)) :
    3^(crest g ++ w).count true < 2^(crest g ++ w).length := by
  by_contra! hi
  rw [List.length_append,List.count_append,crest_length,crest_weight,pow_add 2 (g+1),pow_add 3 g] at hi
  apply hd.not_ge (cheap g _ h)
  have q := Nat.mul_le_mul_left (2^(g+1)) (tail_ceiling hw)
  nlinarith only [hi,q,show 0 < 2^(g+1)*3^w.count true by positivity,show 0 < 3^g*3^w.count true by positivity]

theorem sorted_failure {B : Word} {g R r z : ℕ}
    (cap : 3*4^R*2^(B.length+1+g) ≤ 4*3^R*3^g) (hr : r ≤ R)
    {d : ℤ} (h : d ∈ shifts (crest (2*(B.count false+5)) ++ B ++ crest g ++
      (repeated r [false,true] ++ zeros z))) : d ≤ 0 := by
  apply cheap g _ h
  obtain ⟨eq,wt⟩ := sorted_num r z
  rw [wt]
  have atR : 3*4^r*2^(g+1) ≤ 4*3^r*3^g := by
    have le := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show g+1 ≤ B.length+1+g by omega)
    have hR := (Nat.mul_le_mul_left (3*4^R) le).trans cap
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [pow_add 4,pow_add 3 r] at hR
    have hi := Nat.mul_le_mul_right (4*3^r*3^g)
      (Nat.pow_le_pow_left (by decide : 3 ≤ 4) s)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^s by positivity)
    nlinarith only [hR,hi]
  have he := congrArg (fun x => 2^(g+1)*x) eq
  nlinarith only [he,atR,show 0 < 3^g*3^r by positivity,
    show 0 < 2^(g+1)*3^r by positivity]

end Collatz.Interchange
