module

public import Collatz.Preimages
public import Collatz.ParityPaths

/-! Read each integer leaf's forward parities and reverse them to obtain its
backward branch word. A fixed endpoint and parity word recover the leaf. -/

@[expose] public section
namespace Collatz.InverseTree
open Finset

/-- The parity seen at each successive forward tick, in chronological order. -/
def forwardBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, x => decide (x%2 = 1) :: forwardBits k (tick x)

/-- The successor records the current parity then continues at the tick image. -/
theorem forwardBits_succ (k x : ℕ) :
    forwardBits (k+1) x = decide (x%2 = 1) :: forwardBits k (tick x) := rfl

/-- There is exactly one parity bit per forward tick. -/
theorem forwardBits_length (k x : ℕ) : (forwardBits k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [forwardBits,ih]

/-- Extending the clock appends the parity just before the new endpoint. -/
private theorem bits_extend (k x : ℕ) : forwardBits (k+1) x =
    forwardBits k x ++ [decide ((tick^[k] x)%2 = 1)] := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change decide (x%2=1) :: forwardBits (k+1) (tick x) =
      (decide (x%2=1) :: forwardBits k (tick x)) ++
        [decide ((tick^[k+1] x)%2=1)]
    rw [ih,Function.iterate_succ_apply]
    rfl

/-- The forward endpoint and parity record determine the original integer. -/
private theorem bits_unique (k x y : ℕ) (h : forwardBits k x = forwardBits k y)
    (e : tick^[k] x = tick^[k] y) : x = y := by
  induction k generalizing x y with
  | zero => simpa using e
  | succ k ih =>
    have hp : decide (x%2=1) = decide (y%2=1) := by simpa [forwardBits] using congrArg List.head? h
    have hb : forwardBits k (tick x) = forwardBits k (tick y) := by simpa [forwardBits] using congrArg List.tail h
    have et : tick^[k] (tick x) = tick^[k] (tick y) := by simpa [Function.iterate_succ_apply] using e
    have t := ih _ _ hb et
    unfold tick at t
    by_cases px : x%2=0 <;> by_cases py : y%2=0 <;> simp [px,py] at t <;> simp_all <;> omega

/-- Parity records distinguish leaves that share a fixed endpoint. -/
theorem leaf_words_inj (k z : ℕ) (hz : z%3 ≠ 0) :
    Set.InjOn (fun x => (forwardBits k x).reverse) ↑(inputs k z) := by
  intro x hx y hy e
  apply bits_unique k x y (List.reverse_injective e)
  exact ((mem_inputs hz).mp hx).2.trans ((mem_inputs hz).mp hy).2.symm

/-- Every integer leaf gives exactly one backward word, and all words occur. -/
theorem leaf_words (k z : ℕ) (hz : z%3 ≠ 0) :
    (inputs k z).image (fun x => (forwardBits k x).reverse) = paths k z := by
  have sub : ∀ k z, z%3 ≠ 0 →
      (inputs k z).image (fun x => (forwardBits k x).reverse) ⊆ paths k z := by
    intro k
    induction k with
    | zero => intro z hz; simp [inputs,paths,forwardBits]
    | succ k ih =>
      intro z hz b hb
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
      rw [bits_extend,List.reverse_append]
      have hd : (2*z)%3 ≠ 0 := by omega
      rw [inputs,Finset.mem_union] at hx
      rcases hx with he|ho
      · have e := ((mem_inputs hd).mp he).2
        have parity : decide ((tick^[k] x)%2=1) = false := by rw [e]; simp
        rw [parity]
        apply (mem_false k z _).mpr
        exact ih (2*z) hd (Finset.mem_image.mpr ⟨x,he,rfl⟩)
      · by_cases leg : legal z
        · rw [ite_eq_left leg] at ho
          have e := ((mem_inputs leg.2).mp ho).2
          have parity : decide ((tick^[k] x)%2=1) = true := by
            rw [e]
            simp only [decide_eq_true_eq]
            unfold oddParent
            have := leg.1
            omega
          rw [parity]
          apply (mem_true k z _).mpr
          exact ⟨leg,ih (oddParent z) leg.2 (Finset.mem_image.mpr ⟨x,ho,rfl⟩)⟩
        · simp [leg] at ho
  apply Finset.eq_of_subset_of_card_le (sub k z hz)
  rw [Finset.card_image_iff.mpr (leaf_words_inj k z hz),card_inputs k z hz,card_paths]

end Collatz.InverseTree
