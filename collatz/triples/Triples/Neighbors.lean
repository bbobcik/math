module

public import Triples.Links
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Consecutive changes and signed remainders (Section 5)

The combinatorial description uses two changes with no change strictly
between them. Here we prove that it describes exactly the intervals
encoded by LinkedRun. This also proves uniqueness of the incoming run
at a given upper cut, without choosing any order on the other runs.
-/

@[expose] public section
namespace Collatz.Triples

/-- Two consecutive change positions in an integer's binary expansion. -/
structure Neighbors (x : ℤ) (l c : ℕ) : Prop where
  left : Mark x l
  right : Mark x c
  lt : l < c
  gap : ∀ i, l < i → i < c → ¬ Mark x i

/-- A common upper change determines the preceding change. -/
theorem Neighbors.unique {x : ℤ} {l b c : ℕ} (a : Neighbors x l c)
    (r : Neighbors x b c) : l = b := by
  rcases lt_trichotomy l b with h | h | h
  · exact (a.gap b h r.lt r.left).elim
  · exact h
  · exact (r.gap l h a.lt a.left).elim

/-- The quotient one position below a cut is twice the quotient at
the cut plus the last bit that was removed. -/
theorem cut_digit (x : ℤ) (i : ℕ) :
    upper x i = upper x i % 2 + 2 * upper x (i+1) := by
  rw [upper_add, pow_one]
  exact (Int.emod_add_mul_ediv _ _).symm

/-- Absence of changes inside the interval forces all of its digits
to equal the first one. -/
theorem Neighbors.same {x : ℤ} {l c : ℕ} (a : Neighbors x l c)
    {i : ℕ} (lo : l ≤ i) (hi : i < c) : upper x i % 2 = upper x l % 2 := by
  induction i with
  | zero => rw [show l = 0 by omega]
  | succ i ih =>
    by_cases start : l = i+1
    · rw [start]
    have eq := a.gap (i+1) (by omega) hi
    simp [Mark] at eq
    exact eq.trans (ih (by omega) (by omega))

/-- Sum the identical digits by induction on the number removed. -/
private theorem repeated_digit {x : ℤ} {l c : ℕ} (a : Neighbors x l c)
    (g : ℕ) (fits : l+g ≤ c) :
    upper x l = (2^g - 1) * (upper x l % 2) + 2^g * upper x (l+g) := by
  induction g with
  | zero => simp
  | succ g ih =>
    have step := cut_digit x (l+g)
    rw [a.same (by omega : l ≤ l+g) (by omega)] at step
    rw [pow_succ, ← Nat.add_assoc]
    rw [step] at ih
    exact (ih (by omega)).trans (by ring)

/-- Positions l and c are b+1 and b+1+g. The bit before the run is
opposite, hence the signed remainder is exactly 1 or −2. -/
theorem Neighbors.linked {x : ℤ} {l c : ℕ} (a : Neighbors x l c) :
    LinkedRun x (l-1) (c-l) (rounded x c) := by
  have pos := a.left.1
  have le := a.lt
  refine ⟨by omega, a.right.odd, ?_⟩
  have e := repeated_digit a (c-l) (by omega)
  rw [Nat.add_sub_of_le le.le] at e
  have bit := a.same (by omega : l ≤ c-1) (by omega)
  have tail := cut_digit x (l-1)
  rw [show l-1+1 = l by omega] at tail
  have ne := a.left.2
  unfold rounded
  rw [bit, pow_succ]
  rcases Int.emod_two_eq_zero_or_one (upper x l) with h | h
  · left
    rw [h] at e ⊢
    rw [show upper x (l-1) % 2 = 1 by omega] at tail
    linear_combination tail + 2 * e
  · right
    rw [h] at e ⊢
    rw [show upper x (l-1) % 2 = 0 by omega] at tail
    linear_combination tail + 2 * e

/-- In a signed run all the interior digits agree. Keep the bit at
offset i by dividing the signed remainder by 2^(i+1). -/
private theorem run_digit {x A : ℤ} {b g i : ℕ} (r : LinkedRun x b g A)
    (lt : i < g) :
    upper x (b+1+i) % 2 = if upper x b % 2 = 1 then 0 else 1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le lt
  have p : (2 : ℤ) ≤ 2^(1+i) := le_self_pow₀ (by decide) (by omega)
  have form : (2 : ℤ)^(g+1)*A = 2^(1+i) * (2 * (2^k*A)) := by
    rw [show g+1 = 1+i+(k+1) by omega, pow_add, pow_succ]
    ring
  have ev : (2 : ℤ)^(g+1)*A % 2 = 0 := by rw [pow_succ, mul_right_comm]; omega
  rw [Nat.add_assoc, upper_add]
  rcases r.digits with e | e
  · rw [ite_eq_left (by omega : upper x b % 2 = 1)]
    rw [form] at e
    have d : upper x b / 2^(1+i) = 2 * (2^k*A) := by
      rw [Int.ediv_eq_iff_of_pos (by omega), e]
      constructor <;> linarith
    rw [d]; omega
  · rw [ite_eq_right (by omega : ¬upper x b % 2 = 1)]
    rw [form] at e
    have d : upper x b / 2^(1+i) = 2 * (2^k*A) - 1 := by
      rw [Int.ediv_eq_iff_of_pos (by omega), e]
      constructor <;> linarith
    rw [d]; omega

/-- The run produced by a link has no hidden intervening change. -/
theorem LinkedRun.neighbors {x A : ℤ} {b g : ℕ} (r : LinkedRun x b g A) :
    Neighbors x (b+1) (b+1+g) := by
  refine ⟨r.bottom.1, r.top.1, Nat.lt_add_of_pos_right r.length, ?_⟩
  intro i lo hi m
  have ne := m.2
  have a := run_digit (i := i-(b+1)) r (by omega)
  have d := run_digit (i := i-1-(b+1)) r (by omega)
  rw [show b+1+(i-(b+1)) = i by omega] at a
  rw [show b+1+(i-1-(b+1)) = i-1 by omega] at d
  exact ne (a.trans d.symm)

end Collatz.Triples
