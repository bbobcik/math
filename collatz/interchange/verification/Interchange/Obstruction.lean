module

public import Interchange.Decoder
public import Interchange.Tail
public import Mathlib.Tactic.Linarith

/-! A long rise after a zero prevents every positive shift when
the remaining ordinary offset is small. Its length is free in the
existence theorem. Taking it a little larger treats all shifts alike. -/
@[expose] public section
namespace Collatz.Interchange

theorem num_min (w : Word) : 3^w.count true ≤ num w + 2^w.count true := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simp [num,pow_succ] <;> omega

theorem num_ones (m : ℕ) : num (ones m) + 2^m = 3^m := by
  simpa using (shift_identity (ones m)).symm

theorem num_crest (m : ℕ) : num (crest m) + 2*2^m = 2*3^m := by
  change num (false::ones m) + _ = _
  simp [num]
  have := num_ones m
  omega

@[simp] theorem crest_length (m : ℕ) : (crest m).length = m+1 := by simp [crest,zeros]
@[simp] theorem crest_weight (m : ℕ) : (crest m).count true = m := by simp [crest,zeros]

private theorem room {r : ℕ} (h : 5 ≤ r) : 6*2^r ≤ 3^r := by
  induction r, h using Nat.le_induction with
  | base => decide
  | succ r _ ih => rw [pow_succ,pow_succ]; omega

/-- At a positive shift the first bit must still be zero. After
that first halving even the cheapest placement of all visitor ones
would require a larger ordinary numerator. -/
theorem obstruction {a : ℕ} {w : Word} (ha : 4 ≤ a)
    (bound : 2^(a+1)*num w < 3^(a+w.count true))
    {d : ℤ} (h : d ∈ shifts (crest a ++ w)) : d ≤ 0 := by
  by_contra! hd
  obtain ⟨v,hl,hs,hp⟩ := (shifts_iff _ _).mp h
  have numeq := shift_identity v
  rw [hl,hs] at numeq
  have nat := shift_identity (crest a ++ w)
  rw [List.count_append,crest_weight] at nat hp
  have extra : a+w.count true+1 ≤ v.count true := by omega
  have first : ∃ t, v = false::t := by
    cases v with
    | nil => simp at extra
    | cons b v =>
      cases b
      · exact ⟨_,rfl⟩
      · have odd : 3^(ones a ++ w).count true%2 = 1 := by rw [Nat.pow_mod]; simp
        change shifted (true::v) = shifted (false::(ones a ++ w)) at hs
        simp only [shifted,ite_true,Bool.false_eq_true,ite_false] at hs
        omega
  obtain ⟨t,rfl⟩ := first
  have min := num_min t
  have small := room (show 5 ≤ (false::t).count true by omega)
  have grow := Nat.pow_le_pow_right (by decide : 0 < 3) extra
  rw [pow_succ] at grow
  have upper : num (crest a ++ w) < 3*3^(a+w.count true) := by
    rw [num_append,crest_length,pow_add 3]
    rw [pow_add 3] at bound
    have hc := Nat.mul_le_mul_left (3^w.count true)
      (show num (crest a) ≤ 2*3^a by have := num_crest a; omega)
    rw [mul_left_comm,mul_comm (3^w.count true) (3^a)] at hc
    omega
  simp only [List.count_cons,Bool.false_eq_true,↓reduceIte,num,beq_iff_eq,
    Nat.add_zero] at numeq small grow
  omega

/-- Each pair of odd ticks gains more than a factor of two. Five
extra pairs cover the numerical margin in the remaining offset. -/
theorem rise_room (c : ℕ) : 2^(2*(c+5)+1)*(8*2^c) < 3^(2*(c+5)) := by
  have h := Nat.pow_le_pow_left (by decide : 2^2*2 ≤ 3^2) c
  rw [mul_pow,← pow_mul,← pow_mul] at h
  rw [Nat.mul_add,pow_succ,pow_add,pow_add 3]
  calc
    _ = 16384 * (2^(2*c)*2^c) := by ring
    _ ≤ 16384 * 3^(2*c) := Nat.mul_le_mul_left _ h
    _ < _ := by rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)

theorem no_rise_shift {c : ℕ} {w : Word} (bound : num w ≤ 8*2^c*3^w.count true)
    {d : ℤ} (h : d ∈ shifts (crest (2*(c+5)) ++ w)) : d ≤ 0 := by
  refine obstruction (by omega) ?_ h
  refine (Nat.mul_le_mul_left _ bound).trans_lt ?_
  rw [← mul_assoc,pow_add 3]
  exact Nat.mul_lt_mul_of_pos_right (rise_room c) (by positivity)

end Collatz.Interchange
