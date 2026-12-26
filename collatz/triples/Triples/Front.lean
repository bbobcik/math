module

public import Triples.Chains

/-!
# Accounting for chains between two rows (Section 5)

Before filling the next row we move just the chains guaranteed to
survive. The other histories are closed permanently. The conservation
law is a permutation of lists, so equal widths with equal ages are
still counted with their full multiplicities.
-/

@[expose] public section
namespace Collatz.Triples

/-- Runs preceding the current occurrence. -/
def History.before (a : History) := a.life.runs.dropLast

/-- Histories sorted by chain, including their latest occurrences. -/
def archive (as : List History) := (as.map fun a => a.life.runs).flatten

/-- The part already charged at previous times. -/
def prior (as : List History) := (as.map History.before).flatten

/-- Isolate the present run before summing over the past, so the current row is
counted exactly once. -/
theorem History.split (a : History) : a.life.runs = a.before ++ [a.now] := by
  simp only [before, Lifetime.runs, History.life, List.ofFn_succ', List.concat_eq_append,
    List.dropLast_concat]
  simp [now, a.current]

/-- Group the last entries as one new row. -/
theorem archive_split (as : List History) :
    (archive as).Perm (prior as ++ as.map History.now) := by
  induction as with
  | nil => exact .nil
  | cons a as ih =>
    change (a.life.runs ++ archive as).Perm ((a.before ++ prior as) ++ a.now :: _)
    rw [a.split, List.append_assoc, List.append_assoc]
    exact ((ih.cons a.now).trans List.perm_middle.symm).append_left _

/-- G bounds age plus remaining length by the initial width. -/
structure Front (x : ℕ → ℤ) (t lo hi G : ℕ) (as : List History) : Prop where
  live : ∀ a ∈ as, Active x t lo hi a
  small : ∀ a ∈ as, a.age + a.last ≤ G
  unique : (as.map History.cut).Nodup

/-- Retired chains contribute no residual width. -/
def Closed (t : ℕ) (as : List History) : Prop :=
  ∀ a ∈ as, a.age ≤ t ∧ a.last ≤ 2

/-- Move through one tripling. Each surviving upper cut was already
present, which rules out collisions during this step. -/
theorem Front.move {x : ℕ → ℤ} {t lo hi G : ℕ} {as : List History}
    (f : Front x t lo hi G as) (step : TripleStep (x t) (x (t+1))) :
    ∃ ds ps, Closed t ds ∧ Front x (t+1) lo hi G ps ∧
      ps.map History.cut ⊆ as.map History.cut ∧
      (archive as).Perm (archive ds ++ prior ps) := by
  induction as with
  | nil => exact ⟨[], [], by simp [Closed], ⟨by simp, by simp, by simp⟩, by simp, .nil⟩
  | cons a as ih =>
    have live := f.live a (by simp)
    have size := f.small a (by simp)
    obtain ⟨ne, nd⟩ := List.nodup_cons.mp f.unique
    obtain ⟨ds, ps, closed, next, sub, perm⟩ :=
      ih ⟨fun b hb => f.live b (.tail _ hb), fun b hb => f.small b (.tail _ hb), nd⟩
    by_cases h : 3 ≤ a.last
    · obtain ⟨g, shrink, active⟩ := live.advance step h
      refine ⟨ds, a.push g shrink :: ps, closed, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · simpa only [List.forall_mem_cons] using And.intro active next.live
      · rw [List.forall_mem_cons]
        exact ⟨by simp only [History.push]; omega, next.small⟩
      · exact List.nodup_cons.mpr ⟨fun h => ne (sub h), next.unique⟩
      · exact List.cons_subset_cons _ sub
      · have e : (a.push g shrink).before = a.life.runs := by
          rw [History.before, a.push_runs, List.dropLast_concat]
        change (a.life.runs ++ archive as).Perm (archive ds ++
          ((a.push g shrink).before ++ prior ps))
        rw [e]
        exact (perm.append_left _).trans (List.perm_append_comm_assoc _ _ _)
    · refine ⟨a :: ds, ps, ?_, next, fun _ h => .tail _ (sub h), ?_⟩
      · rw [Closed, List.forall_mem_cons]
        exact ⟨⟨live.links.le_time, by omega⟩, closed⟩
      · change (a.life.runs ++ archive as).Perm ((a.life.runs ++ archive ds) ++ prior ps)
        rw [List.append_assoc]
        exact perm.append_left _

end Collatz.Triples
