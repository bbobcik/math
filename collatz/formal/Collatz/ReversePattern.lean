module

public import Collatz.PatternStatement

/-! Reversing a finite text reflects each complete occurrence of a pattern.
The empty pattern is handled separately because this project's count excludes
the position after the text. -/

@[expose] public section
namespace Collatz.InverseTree
open Finset

/-- A nonempty pattern can only start where its whole length fits. -/
private theorem short_sum (u b : List Bool) (hu : 0 < u.length) :
    hits u b = ∑ i ∈ range (b.length + 1 - u.length),
      if u <+: b.drop i then 1 else 0 := by
  rw [hits_sum]
  let N := b.length + 1 - u.length
  have hn : N ≤ b.length := by dsimp [N]; omega
  change (∑ i ∈ range b.length, if u <+: b.drop i then 1 else 0) =
    ∑ i ∈ range N, if u <+: b.drop i then 1 else 0
  have zero : ∑ i ∈ range (b.length - N),
      (if u <+: b.drop (N+i) then 1 else 0) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hno : ¬ u <+: b.drop (N+i) := by
      intro h
      have len := h.length_le
      simp only [List.length_drop] at len
      dsimp [N] at *
      omega
    simp [hno]
  calc
    (∑ i ∈ range b.length, if u <+: b.drop i then 1 else 0) =
        ∑ i ∈ range (N + (b.length - N)), if u <+: b.drop i then 1 else 0 := by
          rw [Nat.add_sub_of_le hn]
    _ = _ := by rw [sum_range_add, zero, add_zero]

/-- Reflect the start of a complete window. -/
private theorem reflect_window (b : List Bool) (L i : ℕ)
    (hi : i < b.length + 1 - L) (hp : 0 < L) :
    ((b.reverse.drop i).take L).reverse =
      (b.drop (b.length - L - i)).take L := by
  rw [List.reverse_take, List.reverse_drop]
  simp only [List.length_drop, List.length_reverse, List.reverse_reverse]
  rw [List.drop_take]
  congr 2 <;> omega

/-- Reversal preserves the number of overlapping occurrences. -/
theorem hits_reverse (u b : List Bool) : hits u.reverse b.reverse = hits u b := by
  cases u with
  | nil => simp [hits_nil]
  | cons a u =>
    have hp : 0 < (a::u).length := by simp
    rw [short_sum _ _ (by simp), short_sum _ _ hp]
    simp only [List.length_reverse]
    conv_rhs => rw [← Finset.sum_range_reflect]
    apply sum_congr rfl
    intro i hi
    have hi' : i < b.length + 1 - (a::u).length := mem_range.mp hi
    have win := reflect_window b (a::u).length i hi' hp
    have idx : b.length + 1 - (a::u).length - 1 - i =
        b.length - (a::u).length - i := by omega
    rw [idx]
    have iff : (a::u).reverse <+: b.reverse.drop i ↔
        a::u <+: b.drop (b.length - (a::u).length - i) := by
      simp only [List.prefix_iff_eq_take, List.length_reverse]
      constructor <;> intro h
      · have q := congrArg List.reverse h
        rw [win] at q
        simpa using q
      · rw [← win] at h
        have q := congrArg List.reverse h
        simpa using q
    exact if_congr iff rfl rfl

/-- Reversal leaves the Bernoulli weight of a pattern unchanged. -/
private theorem patternProb_reverse (p : ℝ) (u : List Bool) :
    patternProb p u.reverse = patternProb p u := by
  simp [patternProb]

/-- Read a reversed interval with the reversed pattern. -/
private theorem frequency_reverse (u x : List Bool) :
    frequency u x.reverse = frequency u.reverse x := by
  unfold frequency
  rw [← hits_reverse u.reverse x]
  simp

/-- Reflect an admissible half-open interval within the fixed text. -/
private theorem interval_reflect (b : List Bool) {i n : ℕ} (h : i+n ≤ b.length) :
    ((b.reverse.drop i).take n).reverse = (b.drop (b.length-i-n)).take n := by
  cases n with
  | zero => simp
  | succ n =>
    have he := reflect_window b (n+1) i (by omega) (by omega)
    have e : b.length - (n+1) - i = b.length - i - (n+1) := by omega
    simpa [e] using he

/-- Each bad interval in the reversed text reflects to one in the original. -/
private theorem reverse_imp {u b : List Bool} {p ε δ : ℝ} {k : ℕ}
    (h : b.length = k) :
    badInterval u p ε δ k b.reverse → badInterval u.reverse p ε δ k b := by
  rintro ⟨i,n,hi,hn,he⟩
  refine ⟨k-i-n,n,by omega,hn,?_⟩
  have win := interval_reflect b (i := i) (n := n) (by omega)
  rw [h] at win
  have freq := frequency_reverse u.reverse ((b.reverse.drop i).take n)
  simp only [List.reverse_reverse] at freq
  rw [win] at freq
  rw [freq, patternProb_reverse]
  exact he

/-- Reversing the path and pattern gives a bijection of offending intervals. -/
theorem badInterval_reverse {u b : List Bool} {p ε δ : ℝ} {k : ℕ}
    (h : b.length = k) :
    badInterval u p ε δ k b.reverse ↔ badInterval u.reverse p ε δ k b := by
  constructor
  · exact reverse_imp h
  · intro hb
    have hb' : badInterval u.reverse p ε δ k b.reverse.reverse := by simpa using hb
    have g := reverse_imp (u := u.reverse) (b := b.reverse) (p := p) (ε := ε) (δ := δ)
      (k := k) (by simpa using h) hb'
    simpa using g

end Collatz.InverseTree
