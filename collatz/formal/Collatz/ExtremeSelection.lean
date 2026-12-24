module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Selecting an extreme maximizer

Selection by successively maximizing a countable separating family.
The ambient space need not have vector operations. In the stationary optimization
the points are laws and the scores are cylinder probabilities. A splitting
of a law is tested by its effect on the scores.
-/

@[expose] public section
noncomputable section
namespace ExtremeSelection
open Set
variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- At step n+1 keep all points maximizing score n on the preceding set. -/
def stage (S : Set X) (f : ℕ → X → ℝ) : ℕ → Set X
  | 0 => S
  | n + 1 => {x ∈ stage S f n | IsMaxOn (f n) (stage S f n) x}

omit [T2Space X] in
/-- Every finite stage remains compact and nonempty. -/
theorem stages {S : Set X} (compact : IsCompact S) (ne : S.Nonempty)
    {f : ℕ → X → ℝ} (cont : ∀ i, Continuous (f i)) (n : ℕ) :
    IsCompact (stage S f n) ∧ (stage S f n).Nonempty := by
  induction n with
  | zero => exact ⟨compact, ne⟩
  | succ n ih =>
    obtain ⟨x, hx, maximal⟩ := ih.1.exists_isMaxOn ih.2 (cont n).continuousOn
    refine ⟨?_, ⟨x, hx, maximal⟩⟩
    have eq : stage S f (n + 1) = stage S f n ∩ {y | f n x ≤ f n y} := by
      ext y
      exact ⟨fun h => ⟨h.1, h.2 hx⟩, fun h => ⟨h.1, fun _ hz => (maximal hz).trans h.2⟩⟩
    rw [eq]
    exact ih.1.inter_right (isClosed_le continuous_const (cont n))

/-- If a proper weighted average attains a common upper bound then
both terms attain it. -/
theorem split_max {a b m t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (ha : a ≤ m) (hb : b ≤ m) (mix : m = t * a + (1 - t) * b) : a = m ∧ b = m := by
  constructor
  · by_contra e
    nlinarith [mul_pos ht (sub_pos.mpr (ha.lt_of_ne e)),
      mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr hb)]
  · by_contra e
    nlinarith [mul_pos (sub_pos.mpr ht') (sub_pos.mpr (hb.lt_of_ne e)),
      mul_nonneg ht.le (sub_nonneg.mpr ha)]

/-- A point in all stages cannot split into two distinct members of S
whose scores have that point's scores as a proper convex combination.
For a maximizing set, affinity of the original objective is separately
needed to show the components belong to S. -/
theorem extreme {S : Set X} (compact : IsCompact S) (ne : S.Nonempty)
    {f : ℕ → X → ℝ} (cont : ∀ i, Continuous (f i))
    (separate : ∀ y ∈ S, ∀ z ∈ S, (∀ i, f i y = f i z) → y = z) :
    ∃ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ t : ℝ, 0 < t → t < 1 →
      (∀ i, f i x = t * f i y + (1 - t) * f i z) → y = z := by
  have good := stages compact ne cont
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (stage S f) (fun _ _ h => h.1) (fun n => (good n).2) compact
    (fun n => (good n).1.isClosed)
  have all := mem_iInter.mp hx
  refine ⟨x, all 0, ?_⟩
  intro y hy z hz t ht ht' mix
  have stay (n : ℕ) : y ∈ stage S f n ∧ z ∈ stage S f n := by
    induction n with
    | zero => exact ⟨hy, hz⟩
    | succ n ih =>
      have m := (all (n + 1)).2
      obtain ⟨a, b⟩ := split_max ht ht' (m ih.1) (m ih.2) (mix n)
      exact ⟨⟨ih.1, fun _ h => (m h).trans_eq a.symm⟩,
        ⟨ih.2, fun _ h => (m h).trans_eq b.symm⟩⟩
  apply separate y hy z hz
  intro i
  exact le_antisymm ((stay (i + 1)).2.2 (stay i).1) ((stay (i + 1)).1.2 (stay i).2)

/-- For an unbounded domain, compact upper level sets suffice for an
actual maximum. Intersect the levels attained at every candidate. -/
theorem compact_max {S : Set X} (ne : S.Nonempty) (g : X → ℝ)
    (level : ∀ t, IsCompact {x ∈ S | t ≤ g x}) :
    IsCompact {x ∈ S | IsMaxOn g S x} ∧ {x ∈ S | IsMaxOn g S x}.Nonempty := by
  let T (y : S) := {x ∈ S | g y ≤ g x}
  have dir : Directed (fun a b => a ⊇ b) T := by
    intro i j
    rcases le_total (g i) (g j) with h | h
    · exact ⟨j, fun _ e => ⟨e.1, h.trans e.2⟩, Set.Subset.rfl⟩
    · exact ⟨i, Set.Subset.rfl, fun _ e => ⟨e.1, h.trans e.2⟩⟩
  let _ : Nonempty S := ne.to_subtype
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T dir
    (fun y => ⟨y, y.property, le_rfl⟩) (fun y => level (g y)) (fun y => (level (g y)).isClosed)
  have all := Set.mem_iInter.mp hx
  obtain ⟨y, hy⟩ := ne
  have xs := (all ⟨y, hy⟩).1
  have m : IsMaxOn g S x := fun z hz => (all ⟨z, hz⟩).2
  have eq : {z ∈ S | IsMaxOn g S z} = {z ∈ S | g x ≤ g z} := by
    ext z
    exact ⟨fun h => ⟨h.1, h.2 xs⟩, fun h => ⟨h.1, fun _ hz => (m hz).trans h.2⟩⟩
  exact ⟨eq.symm ▸ level (g x), x, xs, m⟩

/-- An extreme point of a maximizing face is extreme in the full
domain when the objective respects proper mixtures. No boundedness of
the mean on the full domain is assumed. -/
theorem affine_max {S : Set X} (ne : S.Nonempty) (g : X → ℝ)
    (level : ∀ t, IsCompact {x ∈ S | t ≤ g x})
    {f : ℕ → X → ℝ} (cont : ∀ i, Continuous (f i))
    (sep : ∀ y ∈ S, ∀ z ∈ S, (∀ i, f i y = f i z) → y = z)
    (affine : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ t : ℝ, 0 < t → t < 1 →
      (∀ i, f i x = t * f i y + (1 - t) * f i z) → g x = t * g y + (1 - t) * g z) :
    ∃ x ∈ S, IsMaxOn g S x ∧ ∀ y ∈ S, ∀ z ∈ S, ∀ t : ℝ, 0 < t → t < 1 →
      (∀ i, f i x = t * f i y + (1 - t) * f i z) → y = z := by
  obtain ⟨hc, hn⟩ := compact_max ne g level
  obtain ⟨x, hx, ex⟩ := extreme hc hn cont (fun y hy z hz => sep y hy.1 z hz.1)
  refine ⟨x, hx.1, hx.2, ?_⟩
  intro y hy z hz t ht ht' mix
  obtain ⟨a, b⟩ := split_max ht ht' (hx.2 hy) (hx.2 hz) (affine x hx.1 y hy z hz t ht ht' mix)
  exact ex y ⟨hy, fun _ e => (hx.2 e).trans_eq a.symm⟩
    z ⟨hz, fun _ e => (hx.2 e).trans_eq b.symm⟩ t ht ht' mix

end ExtremeSelection
