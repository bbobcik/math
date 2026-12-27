module

public import Interchange.Pools

/-! A lower bound for the cost of reaching −34. For a path of length l
and weight p the relevant ratio is 2^(7l) / 2^(11p). A full turn of
length eleven and weight seven leaves it unchanged. -/
@[expose] public section
namespace Collatz.Interchange.Example

/-- Stop at the first magnitude 34. The initial seven in the score
clears the smallest possible denominator, attained from 17. -/
def first : ℕ → ℕ → Option ℤ
  | 0, a => if a = 34 then some 7 else none
  | i+1, a => if a = 34 then some 7 else
      (first i (mag a)).map (fun h => h + 7 - 11 * (a%2 : ℕ))

/-- The seven entries printed in the paper exhaust all successful
starts below 37. The signed exponents in the entire table are
nonnegative, so conversion to natural powers loses nothing. -/
theorem first_entries :
    (List.range 37).filterMap (fun a => (first 11 a).map (fun h => (a,h))) =
      [(17,0),(21,2),(23,3),(25,4),(31,6),(33,7),(34,7)] ∧
    small.all (fun a => match first 11 a with
      | none => true
      | some h => decide (0 ≤ h)) = true := by decide +kernel

/-- The factor 35^7 bounds the small starting magnitudes. Outside the
closed set the bound comes directly from growth of the magnitude. -/
def score (a : ℕ) :=
  if small.contains a then
    match first 11 a with
    | none => 0
    | some h => 35^7*2^h.toNat
  else 128*a^7

theorem score_table : score 34 = 128*35^7 ∧
    small.all (fun a =>
      (score a == 0 || (35^7 ≤ score a && 128*a^7 ≤ score a)) &&
      (score (mag a) == 0 ||
       (0 < score a && (if a%2 = 1 then 2048 else 1)*score a ≤ 128*score (mag a)))) =
    true := by decide +kernel

theorem score_lower {a : ℕ} (h : 0 < score a) :
    35^7 ≤ score a ∧ 128*a^7 ≤ score a := by
  by_cases ha : a ∈ small
  · have t := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp score_table.2 _ ha)).1
    simpa [Nat.ne_of_gt h] using t
  · have hi : 37 ≤ a := le_of_not_gt (fun e => ha (List.mem_append_left _ (List.mem_range.mpr e)))
    have bound := Nat.pow_le_pow_left (show 35 ≤ a by omega) 7
    simp [score,ha]
    omega

theorem score_step {a : ℕ} (h : 0 < score (mag a)) :
    0 < score a ∧ (if a%2 = 1 then 2048 else 1)*score a ≤ 128*score (mag a) := by
  by_cases ha : a ∈ small
  · have t := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp score_table.2 _ ha)).2
    simpa [Nat.ne_of_gt h] using t
  · have hi : 37 ≤ a := le_of_not_gt (fun e => ha (List.mem_append_left _ (List.mem_range.mpr e)))
    have g := step (K := 7) (E := 11) hi (by decide) (by decide) (by decide)
    have val : score a = 128*a^7 := by simp [score,ha]
    rw [val,mul_left_comm]
    have low := (score_lower h).2
    exact ⟨by positivity, Nat.mul_le_mul_left 128 (g.trans low)⟩

/-- An unrestricted arrival in the negative reference cycle has both
a minimum cost and a cost proportional to its initial magnitude. -/
theorem score_path {a x l b : ℕ} (e : x+a = 2^l*b) (hit : mag^[l] a = 34) :
    0 < score a ∧ (2^11)^odds x l*score a ≤ (2^7)^l*(128*35^7) := by
  induction l generalizing a x b with
  | zero =>
    change a = 34 at hit
    subst a
    rw [score_table.1]
    simp [odds,InverseTree.forwardBits]
  | succ l ih =>
    rw [Function.iterate_succ_apply] at hit
    rw [pow_succ,mul_right_comm] at e
    have same : x%2 = a%2 := by omega
    have next : tick x + mag a = 2^l*((if a%2=1 then 3 else 1)*b) := by
      rw [mul_left_comm]
      unfold tick mag
      split_ifs <;> omega
    obtain ⟨hp,he⟩ := ih next hit
    obtain ⟨ha,hs⟩ := score_step hp
    have mult : (2^11)^odds x (l+1) =
        (2^11)^odds (tick x) l * (if a%2 = 1 then 2048 else 1) := by
      by_cases odd : a%2=1 <;> simp [odds,InverseTree.forwardBits_succ,same,odd,pow_succ]
    refine ⟨ha,?_⟩
    rw [mult,mul_assoc,pow_succ' (2^7) l]
    apply (Nat.mul_le_mul_left _ hs).trans
    rw [mul_left_comm,mul_assoc]
    exact Nat.mul_le_mul_left _ he

end Collatz.Interchange.Example
