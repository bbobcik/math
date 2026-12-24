module

public import Collatz.CyclicSample

/-! Compare starts wholly inside each sampled word with windows of the
cyclic sample. Only starts near the end can cross the cyclic join, so
at most the pattern length per sampled word can contribute an error. -/

@[expose] public section
noncomputable section
namespace StationaryWords.CyclicSample
open Finset

/-- Count starting positions in the word whose remaining suffix has the
pattern as a prefix. Positions always refer to the unwrapped word. -/
def starts (u b : List ℕ) : ℕ :=
  ∑ i ∈ Finset.range b.length, if u <+: b.drop i then 1 else 0

variable {J : Type} [Fintype J] [Nonempty J] {m : ℕ} [NeZero m]

omit [Fintype J] [Nonempty J] in
/-- A window ending before the join agrees with the corresponding
ordinary suffix. -/
theorem window_before_join (U : J → Word m) (u : List ℕ) (j : J) (i : ℕ)
    (hi : i + u.length ≤ m) :
    read shift (symbol U) u.length (shift^[i] (origin j)) =
      ((Word.list m (U j)).drop i).take u.length := by
  have h := prefix_eq U j (i + u.length) hi
  rw [read_add] at h
  have len : (read shift (symbol U) i (origin j)).length = i := by
    rw [prefix_eq U j i (by omega), List.length_take, Word.length, Nat.min_eq_left (by omega)]
  have d := congrArg (List.drop (read shift (symbol U) i (origin j)).length) h
  rw [List.drop_append_length, len, List.drop_take] at d
  simpa using d

omit [Fintype J] [Nonempty J] in
/-- In a single word, the unwrapped and cyclic indicator sums differ
only in the last `u.length` possible positions. -/
theorem word_bound (U : J → Word m) (u : List ℕ) (j : J) :
    |(starts u (Word.list m (U j)) : ℝ) -
      ∑ i ∈ range m, (if read shift (symbol U) u.length (shift^[i] (origin j)) = u then (1:ℝ) else 0)|
      ≤ u.length := by
  let a : ℕ → ℝ := fun i => if u <+: (Word.list m (U j)).drop i then 1 else 0
  let b : ℕ → ℝ := fun i => if read shift (symbol U) u.length (shift^[i] (origin j)) = u then 1 else 0
  have eq (i : ℕ) (hi : i < m - u.length) : a i = b i := by
    have h := window_before_join U u j i (by omega)
    unfold a b
    simp only [h, List.prefix_iff_eq_take, eq_comm]
  have range_eq : (starts u (Word.list m (U j)) : ℝ) = ∑ i ∈ range m, a i := by
    unfold starts a
    rw [Word.length]
    push_cast
    rfl
  rw [range_eq, ← sum_sub_distrib]
  calc
    |∑ i ∈ range m, (a i - b i)| ≤ ∑ i ∈ range m, |a i - b i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range m, (if i < m - u.length then (0:ℝ) else 1) := by
      apply sum_le_sum
      intro i hi
      split
      · next h => rw [eq i h, sub_self, abs_zero]
      · unfold a b
        split <;> split <;> norm_num
    _ = (m - (m-u.length) : ℕ) := by
      have hm : m - u.length ≤ m := Nat.sub_le _ _
      have split := sum_range_add (fun i => if i < m-u.length then (0:ℝ) else 1)
        (m-u.length) (m-(m-u.length))
      have lo : ∑ i ∈ range (m-u.length), (if i < m-u.length then (0:ℝ) else 1) = 0 := by
        apply sum_eq_zero
        intro i hi
        simp [mem_range.mp hi]
      have high : ∑ i ∈ range (m-(m-u.length)),
          (if m-u.length+i < m-u.length then (0:ℝ) else 1) = (m-(m-u.length) : ℕ) := by
        simp
      have hsum : m-u.length + (m-(m-u.length)) = m := by omega
      rw [hsum,lo,high,zero_add] at split
      exact split
    _ ≤ u.length := by exact_mod_cast (show m - (m-u.length) ≤ u.length by omega)

/-- Counting windows in the periodic law differs from counting starts
inside the finite words by at most one pattern length per word. -/
theorem starts_bound (U : J → Word m) (u : List ℕ) :
    |(∑ j : J, (starts u (Word.list m (U j)) : ℝ)) -
      Fintype.card J * (m:ℝ) * law U u| ≤ (Fintype.card J:ℝ) * u.length := by
  have cpos : 0 < (Fintype.card J:ℝ) * m :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr (NeZero.pos m))
  have law_eq : (Fintype.card J:ℝ) * m * law U u =
      ∑ j : J, ∑ i ∈ range m,
        (if read shift (symbol U) u.length (shift^[i] (origin j)) = u then (1:ℝ) else 0) := by
    unfold law periodic weight
    rw [mul_sum, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    simp only [phase, Fin.cast_val_eq_self]
    split
    · exact mul_inv_cancel₀ (ne_of_gt cpos)
    · simp
  rw [law_eq, ← sum_sub_distrib]
  calc
    |∑ j : J, ((starts u (Word.list m (U j)) : ℝ) -
      ∑ i ∈ range m, (if read shift (symbol U) u.length (shift^[i] (origin j)) = u then (1:ℝ) else 0))|
        ≤ ∑ j : J, |(starts u (Word.list m (U j)) : ℝ) -
          ∑ i ∈ range m, (if read shift (symbol U) u.length (shift^[i] (origin j)) = u then (1:ℝ) else 0)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : J, (u.length:ℝ) := sum_le_sum fun j _ => word_bound U u j
    _ = (Fintype.card J:ℝ) * u.length := by simp

end StationaryWords.CyclicSample
