module

public import Interchange.Affine

/-! Estimates with an allowance on odd departures. An even departure
can be inserted at no charge. Removing excess odds from a visitor changes
the origin for the estimate, never for the final test of eligibility. -/
@[expose] public section
namespace Collatz.Interchange

theorem bit_counts (w : Word) : w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp <;> omega

/-- Among records of the same weight and length the largest shifted
offset is obtained by spending all the halvings first. -/
theorem offset_bound (w : Word) :
    shifted w + 3^w.count true ≤ 3^w.count true * 2^w.count false := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b
    · simp [shifted,pow_succ]
      rw [← mul_assoc]
      omega
    · simp [shifted,pow_succ]
      rw [mul_right_comm _ 3]
      omega

/-- Growth of height plus one costs an odd tick. The exponent h
is an upper bound and may exceed the duration. -/
theorem allowance {x s h : ℕ} (a : odds x s ≤ h) :
    2^h*(height x s+1) ≤ 3^h*(x+1) := by
  induction s generalizing x h with
  | zero =>
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) h)
  | succ s ih =>
    change 2^h*(height (tick x) s+1) ≤ _
    by_cases hx : x%2 = 1
    · simp [odds,InverseTree.forwardBits_succ,hx] at a
      cases h with
      | zero => omega
      | succ h =>
        have e : 2*(tick x+1) = 3*(x+1) := by unfold tick; rw [ite_eq_right (by omega)]; omega
        have h' := Nat.mul_le_mul_left 2 (ih (x := tick x) (h := h) (Nat.le_of_succ_le_succ a))
        rw [← mul_assoc, ← pow_succ', mul_left_comm 2 (3^h), e, ← mul_assoc, ← pow_succ] at h'
        exact h'
    · simp [odds,InverseTree.forwardBits_succ,hx] at a
      have lo : tick x+1 ≤ x+1 := by unfold tick; rw [ite_eq_left (by omega)]; omega
      exact (ih (x := tick x) (h := h) a).trans (Nat.mul_le_mul_left _ lo)

/-- Spend at most h odd departures before the retained start. If any
are spent, the last removed input is odd. This detail will distinguish
a possible origin from an impossible odd successor. -/
theorem trim {x s h m : ℕ} (a : odds x s ≤ h+m) :
    ∃ i r, s = i+r ∧ odds x i ≤ h ∧ odds (height x i) r ≤ m ∧
      (i = 0 ∨ (odds (height x i) r = m ∧ height x i % 3 = 2)) := by
  by_cases low : odds x s ≤ m
  · exact ⟨0,s,(Nat.zero_add _).symm,Nat.zero_le _,low,Or.inl rfl⟩
  let d := odds x s - m
  have ex : ∃ i, i ≤ s ∧ d ≤ odds x i := ⟨s,le_rfl,by omega⟩
  let i := Nat.find ex
  obtain ⟨hs,hi⟩ := Nat.find_spec ex
  change i ≤ s at hs
  change d ≤ odds x i at hi
  have pos : 0 < i := by
    by_contra! h
    rw [show i = 0 by omega,show odds x 0 = 0 from rfl] at hi
    omega
  have prev : odds x (i-1) < d :=
    Nat.lt_of_not_ge (fun e => Nat.find_min ex (show i-1 < i by omega) ⟨by omega,e⟩)
  have st := odds_add x (i-1) 1
  have step := height_succ x (i-1)
  rw [Nat.sub_add_cancel pos] at st step
  have one : odds (height x (i-1)) 1 = 1 := by
    have := odds_le (height x (i-1)) 1
    omega
  have odd : height x (i-1)%2 = 1 := by
    by_contra h
    simp [odds,InverseTree.forwardBits,h] at one
  have e := odds_add x i (s-i)
  rw [Nat.add_sub_of_le hs] at e
  refine ⟨i,s-i,by omega,by omega,by omega,Or.inr ⟨by omega,?_⟩⟩
  rw [step,tick,ite_eq_right (by omega)]
  omega

end Collatz.Interchange
