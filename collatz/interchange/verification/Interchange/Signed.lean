module

public import Interchange.Affine
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases

/-! Negative inputs and the long-run estimate. Subtracting a dyadic
multiple leaves every parity unchanged. When the difference is
negative, follow its magnitude. We never discard an inverse branch. -/
@[expose] public section
namespace Collatz.Interchange

/-- At input −a this is the magnitude of the next value. -/
def mag (a : ℕ) := if a%2 = 0 then a/2 else (3*a-1)/2

theorem mag_pos {a : ℕ} (h : 0 < a) : 0 < mag a := by
  unfold mag
  split <;> omega

/-- A small correction to eight times the square. The three exceptional
values make the one-step inequalities hold even at 3 → 4 → 2 and
5 → 7 → 10. Only paths ending above magnitude one need them. -/
def potential (a : ℕ) :=
  if a = 2 ∨ a = 4 then 9*a^2 else if a = 7 then 400 else 8*a^2

theorem bounds (a : ℕ) : 8*a^2 ≤ potential a ∧ potential a ≤ 9*a^2 := by
  unfold potential
  split_ifs with h h
  · omega
  · subst a; decide
  · omega

/-- For an odd departure the potential at least doubles. For an even
departure it loses at most a factor of four. -/
theorem potential_step {a : ℕ} (ha : 1 < mag a) :
    (if a%2 = 1 then 8 else 1)*potential a ≤ 4*potential (mag a) := by
  by_cases h : a ≤ 7
  · interval_cases a <;> first | exact absurd ha (by decide) | decide
  have lower := (bounds (mag a)).1
  have e : potential a = 8*a^2 := by unfold potential; split_ifs <;> omega
  rw [e]
  by_cases he : a%2 = 0
  · rw [ite_eq_right (by omega)]
    have eq : a = 2 * mag a := by unfold mag; rw [ite_eq_left he]; omega
    nlinarith only [lower,congrArg (fun z : ℕ => z^2) eq]
  · rw [ite_eq_left (by omega)]
    have eq : 2*mag a + 1 = 3*a := by unfold mag; rw [ite_eq_right he]; omega
    nlinarith only [lower,congrArg (fun z : ℕ => z^2) eq,eq,
      Nat.mul_le_mul (show 8 ≤ a by omega) (show 8 ≤ a by omega),
      Nat.mul_le_mul_left a (show 8 ≤ a by omega)]

/-- An arithmetic progression of starts ending at a fixed negative
reference value. The parity comparison uses the even displacement at
every cut before the last. -/
theorem subtract_path {x a b l : ℕ} (ha : 0 < a) (e : x+a = 2^l*b) :
    height x l + mag^[l] a = 3^odds x l*b ∧
    (1 < mag^[l] a → 1 < a ∧ 8^odds x l*potential a ≤ 4^l*potential (mag^[l] a)) := by
  induction l generalizing x a b with
  | zero => simp [height,odds,InverseTree.forwardBits] at e ⊢; exact e
  | succ l ih =>
    let g := if a%2 = 1 then 3 else 1
    let j := if a%2 = 1 then 8 else 1
    rw [pow_succ, mul_right_comm] at e
    have same : x%2 = a%2 := by omega
    have h : tick x + mag a = 2^l*(g*b) := by
      rw [mul_left_comm]
      unfold tick mag g
      split_ifs <;> omega
    have p : 3^odds x (l+1) = 3^odds (tick x) l * g ∧
        8^odds x (l+1) = 8^odds (tick x) l * j := by
      by_cases odd : a%2=1 <;> simp [odds,InverseTree.forwardBits_succ,same,odd,g,j,pow_succ]
    obtain ⟨eq,hg⟩ := ih (mag_pos ha) h
    rw [Function.iterate_succ_apply, p.1,p.2,mul_assoc]
    refine ⟨eq,fun ht => ?_⟩
    obtain ⟨hm,hb⟩ := hg ht
    have gt : 1 < a := by unfold mag at hm; split at hm <;> omega
    refine ⟨gt,?_⟩
    rw [mul_assoc, pow_succ']
    apply (Nat.mul_le_mul_left _ (potential_step hm)).trans
    rw [mul_left_comm, mul_assoc]
    exact Nat.mul_le_mul_left 4 hb

end Collatz.Interchange
