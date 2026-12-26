module

public import Triples.GridCheck
public import Triples.Multiplicity

/-!
# Reading a graph charge in a measured word (Appendix A)

Four table lookups count the set bits of the mask of triple starts.
The kernel checks the table on all 32 arguments. Each counted start
injects into the measured window by translating its highest bit.
-/

@[expose] public section
namespace Collatz.Triples.Grid
open Finset

/-- Count a consecutive group of five bits. -/
theorem count5_eq (x : ℕ) :
    count5 x = ∑ i ∈ range 5, if x.testBit i then 1 else 0 := by
  let f := fun y : ℕ => ∑ i ∈ range 5, if y.testBit i then (1 : ℕ) else 0
  have check : ∀ i : Fin 32, count5 i = f i := by
    unfold f
    simp only [sum_range_succ,sum_range_zero]
    decide +kernel
  have eq : count5 x = count5 (x%2^5) := by
    unfold count5
    norm_num
  rw [eq,check ⟨x%2^5,Nat.mod_lt _ (by decide)⟩]
  unfold f
  apply sum_congr rfl
  intro i hi
  simp only [Nat.testBit_mod_two_pow,decide_eq_true (mem_range.mp hi),Bool.true_and]

/-- Count the twenty possible starting positions, not just the
number of nonempty runs. -/
theorem countWord_eq (x : ℕ) :
    countWord x = ((range 20).filter (fun i => hit x i)).card := by
  let t := x &&& (x >>> 1) &&& (x >>> 2)
  have part (b : ℕ) : count5 (t >>> b) =
      ∑ i ∈ range 5, if hit x (b+i) then 1 else 0 := by
    rw [count5_eq]
    apply sum_congr rfl
    intro i _
    simp only [t,Nat.testBit_shiftRight,Nat.testBit_and,hit,
      show 1+(b+i) = b+i+1 by omega,show 2+(b+i) = b+i+2 by omega]
    rfl
  rw [card_filter,show 20 = 15+5 by rfl,sum_range_add,
    show 15 = 10+5 by rfl,sum_range_add _ 10 5,
    show 10 = 5+5 by rfl,sum_range_add _ 5 5]
  have zero := part 0
  simp only [Nat.shiftRight_zero,Nat.zero_add] at zero
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) zero (part 5)) (part 10)) (part 15)

/-- The graph word is a contiguous binary subword. Zero padding in
the finite test cannot manufacture a triple above the word. -/
theorem subword_le (x b w K : ℕ) (fits : b+w ≤ K) :
    countWord (x/2^b%2^w) ≤ copies x K := by
  rw [countWord_eq,← hits_card,← Nat.shiftRight_eq_div_pow]
  apply card_le_card_of_injOn (fun i => b+i+2)
  · intro i hi
    have h := (mem_filter.mp hi).2
    simp only [hit,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      Bool.and_eq_true,decide_eq_true_eq] at h
    change b+i+2 ∈ hits x K
    rw [hits,mem_filter,mem_range,Nat.add_sub_cancel]
    refine ⟨by omega,by omega,?_⟩
    simp only [hit,Bool.and_eq_true,Nat.add_assoc]
    exact ⟨⟨h.1.1.2,h.1.2.2⟩,h.2.2⟩
  · intro i _ j _ e
    dsimp at e
    omega

end Collatz.Triples.Grid
