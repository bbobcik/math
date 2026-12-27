module

public import Interchange.Levels

/-! Pass to one infinite sequence of bits by finite branching. The
positive inputs for different record lengths are never identified. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

open Classical

def recordOf (V : ℕ → Bool) (L : ℕ) := List.ofFn fun i : Fin L => V i.val

@[simp] theorem record_length (V : ℕ → Bool) (L : ℕ) : (recordOf V L).length = L :=
  List.length_ofFn

theorem record_succ (V : ℕ → Bool) (L : ℕ) :
    recordOf V (L+1) = recordOf V L ++ [V L] := by
  unfold recordOf
  rw [List.ofFn_succ',List.concat_eq_append]
  rfl

theorem record_extension (V : ℕ → Bool) {L S : ℕ} (h : L ≤ S) :
    ∃ z, recordOf V S = recordOf V L ++ z := by
  induction S,h using Nat.le_induction with
  | base => exact ⟨[],(List.append_nil _).symm⟩
  | succ S _ ih =>
    obtain ⟨z,e⟩ := ih
    rw [record_succ,e,List.append_assoc]
    exact ⟨_,rfl⟩

private def extendsFar (w : Word) :=
  ∀ M : ℕ, ∃ j ≥ M, ∃ v, quality j [] (w++v) ∧ (w++v).length = level j

private theorem start : extendsFar [] := by
  intro M
  obtain ⟨d,next,s,q⟩ := levels M
  obtain ⟨v,hv⟩ := (next []).exists_word
  exact ⟨M,le_rfl,v,q _ _ hv,(s.law []).len _ hv⟩

private theorem extend (w : Word) (h : extendsFar w) :
    ∃ a : Bool, extendsFar (w++[a]) := by
  by_contra! no
  have bad (a : Bool) := no a
  unfold extendsFar at bad
  push Not at bad
  obtain ⟨i,hi⟩ := bad false
  obtain ⟨k,hk⟩ := bad true
  obtain ⟨j,hj,v,q,len⟩ := h (w.length+i+k)
  cases v with
  | nil =>
    have := level_size j
    rw [List.append_nil] at len
    omega
  | cons a v =>
    cases a
    · exact hi j (by omega) v (by simpa using q) (by simpa using len)
    · exact hk j (by omega) v (by simpa using q) (by simpa using len)

private theorem diagonal : ∃ V, ∀ L, extendsFar (recordOf V L) := by
  let S := {w : Word // extendsFar w}
  let bit := fun w : S => Classical.choose (extend _ w.property)
  let next := fun w : S =>
    (⟨w.val ++ [bit w],Classical.choose_spec (extend _ w.property)⟩ : S)
  let chain := fun i : ℕ => next^[i] (⟨[],start⟩ : S)
  let V := fun i => bit (chain i)
  have he (L) : recordOf V L = (chain L).val := by
    induction L with
    | zero => rfl
    | succ L ih =>
      rw [record_succ,ih]
      have eq : chain (L+1) = next (chain L) := Function.iterate_succ_apply' ..
      rw [eq]
  exact ⟨V,fun L => by rw [he]; exact (chain L).property⟩

structure History (V : ℕ → Bool) : Prop where
  band : ∀ L, bounded 9600 (recordOf V L)
  tests : ∀ i L, respects i [] (recordOf V L)

/-- Every specified test is decided by a finite prefix. It therefore
holds on the selected history at any specified position. -/
theorem history_exists : ∃ V, History V := by
  obtain ⟨V,h⟩ := diagonal
  refine ⟨V,fun L => ?_,fun i L => ?_⟩
  · obtain ⟨_,_,v,q,_⟩ := h L 0
    have a : bounded 4800 [] := slope_range (by simp)
    exact (q.1 a).2 _ v rfl
  · obtain ⟨j,hj,v,q,_⟩ := h L (i+1)
    intro u y z eq start len
    exact q.2 i hj u y (z++v) (by rw [eq,List.append_assoc (u++y)]) start len

/-- At every completed scale the very first block rules out all
small positive lifts, also for longer records that extend it. -/
theorem History.large {V : ℕ → Bool} (h : History V) {j n L : ℕ}
    (l : level (j+1) ≤ L) (a : realizes n (recordOf V L)) : 2^level j < n := by
  obtain ⟨v,e⟩ := record_extension V l
  rw [e] at a
  have g := h.tests j L [] (recordOf V (level (j+1))) v e (dvd_zero _) (record_length ..)
  have r := (split_word.mp a).1
  by_contra! small
  have p := r.1
  apply g
  apply Or.inl
  refine ⟨n-1,List.mem_range.mpr (by omega),?_⟩
  have eq := r.2
  rw [record_length] at eq
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  exact eq.symm

end Collatz.Interchange
