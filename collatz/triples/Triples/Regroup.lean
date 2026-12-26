module

public import Triples.Lifetimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Grouping occurrence sums by lifetime (Section 5)

Rows list runs by position, chains list them by age. For the summation
argument a permutation of the two flattened lists suffices, even if
many occurrences share the same width and age. We keep the cost of the
last width separate because a chain can end at the time boundary.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples

/-- A lifetime of n occurrences. Only the values of w below n matter.
The final width g bounds all earlier widths after adding twice the
lifetime, since the low end moves by at most two at each link. -/
structure Lifetime where
  n : ℕ
  g : ℕ
  w : ℕ → ℕ
  sizes : ∀ i < n, w i ≤ g + 2*n

/-- One run at each successive age. -/
def Lifetime.runs (a : Lifetime) : List Run :=
  List.ofFn fun i : Fin a.n => ⟨a.w i, i⟩

/-- Sum of the lifetime powers and the corresponding sum of final
width powers. These two quantities play different roles in absorption. -/
def totalMass (β : ℝ) (f : Lifetime → ℕ) (as : List Lifetime) : ℝ :=
  (as.map fun a => mass β (f a)).sum

/-- Sum by age within a lifetime, retaining each occurrence even when several runs
have the same width. -/
private theorem Lifetime.sum_runs (a : Lifetime) (f : Run → ℝ) :
    (a.runs.map f).sum = ∑ i ∈ Finset.range a.n, f ⟨a.w i, i⟩ := by
  rw [Lifetime.runs, List.map_ofFn, List.sum_ofFn,
    ← Fin.sum_univ_eq_sum_range (fun i => f ⟨a.w i, i⟩)]
  rfl

/-- The β-moment over all occurrences bounds the sum of lifetime powers. -/
theorem regroup_lower {β : ℝ} (hb : 0 < β) (hb1 : β ≤ 1) (as : List Lifetime) :
    totalMass β Lifetime.n as ≤ 2 * moment β (as.map Lifetime.runs).flatten +
      ((as.map Lifetime.runs).flatten.length : ℝ) := by
  induction as with
  | nil => simp [totalMass, moment]
  | cons a rest ih =>
    have e := lifetime_lower hb hb1 a.n
    rw [← a.sum_runs (fun r => (r.age : ℝ)^β)] at e
    have len : a.runs.length = a.n := List.length_ofFn
    simp only [totalMass, moment, List.map_cons, List.flatten_cons, List.map_append,
      List.sum_append, List.sum_cons, List.length_append, Nat.cast_add, len] at ih ⊢
    linarith

/-- Sum the individual expense estimates. The coefficient is independent
of both the number of chains and the length of the observation. -/
theorem regroup_upper {β ε δ : ℝ} (hb : 0 < β) (hb1 : β ≤ 1)
    (he : 0 < ε) (hd : 0 < δ) (as : List Lifetime) :
    ((as.map Lifetime.runs).flatten.map (expense β ε δ)).sum ≤
      3 * (δ^(1-β) + ε / β) * (totalMass β Lifetime.n as + totalMass β Lifetime.g as) := by
  induction as with
  | nil => simp [totalMass]
  | cons a rest ih =>
    have e := lifetime_expense hb hb1 he hd a.n a.g a.w a.sizes
    rw [← a.sum_runs (expense β ε δ)] at e
    simp only [totalMass, List.map_cons, List.flatten_cons, List.map_append,
      List.sum_append, List.sum_cons] at ih ⊢
    linarith

/-- A list of rows from a common integer trajectory. The order and
particular positions do not matter to the sum. Only rows cut off above need an age bound n. -/
def Rows (x : ℕ → ℤ) (n : ℕ) (rows : List (List Run)) : Prop :=
  ∀ rs ∈ rows, ∃ t b, Row x t b rs ∧
    ((∀ r ∈ rs, r.age ≤ n) ∨ upper (x t) (b + width rs) = 0)

/-- Finite double counting. R is the total number of occurrences.
The width of the observed strip enters later through final widths and
the age cutoff n. Here the number of rows enters only in the loss
for one unpaired run per row. -/
theorem regroup {β ε δ : ℝ} (hb : 0 < β) (hb1 : β < 1)
    (he : 0 < ε) (hd : 0 < δ) :
    ∃ H : ℕ, ∀ (x : ℕ → ℤ) (n : ℕ) (rows : List (List Run)) (as : List Lifetime),
      Rows x n rows → rows.flatten.Perm (as.map Lifetime.runs).flatten →
      let R := (rows.flatten.length : ℝ)
      let A := totalMass β Lifetime.n as
      let B := totalMass β Lifetime.g as
      (1-β)/4 * (A-R) ≤ 3 * (δ^(1-β) + ε/β) * (A+B) +
        rows.length * ((n : ℝ)^β / β) + H * R := by
  obtain ⟨H, row⟩ := weighted_row hb hb1 he hd
  refine ⟨H, ?_⟩
  intro x n rows as valid eq R A B
  have sumrows : (1-β)/2 * moment β rows.flatten ≤
      (rows.flatten.map (expense β ε δ)).sum +
        rows.length * ((n : ℝ)^β / β) + H * (rows.flatten.length : ℝ) := by
    clear eq R
    induction rows with
    | nil => simp [moment]
    | cons rs rest ih =>
      obtain ⟨t,b,good,ages⟩ := valid rs (by simp)
      have e := row x t b n rs good ages
      have tail := ih (fun s hs => valid s (by simp [hs]))
      simp only [moment, List.flatten_cons, List.map_append, List.sum_append,
        List.length_cons, List.length_append, Nat.cast_add, Nat.cast_one] at e tail ⊢
      linarith
  have lower := regroup_lower hb hb1.le as
  have upper := regroup_upper hb hb1.le he hd as
  rw [← eq.length_eq, moment, ← (eq.map _).sum_eq] at lower
  rw [← (eq.map _).sum_eq] at upper
  unfold moment at sumrows
  unfold A B R
  linarith only [mul_le_mul_of_nonneg_left lower (sub_nonneg.mpr hb1.le), upper, sumrows]

end Collatz.Triples
