module

public import Triples.Sweep

/-!
# Sorting occurrences by time and by upper cut (Section 5)

Induct on the last row, starting with no incoming histories.
At a transition we first close the short histories and then fill the
next row. The terminal list is the only source of residual widths.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Finset

variable {x : ℕ → ℤ} {t lo hi G n : ℕ} {w : ℕ → ℕ}

/-- Total changes observed at times 0 through T−1, inclusive of
both spatial boundaries. -/
def census (x : ℕ → ℤ) (lo hi T : ℕ) :=
  ∑ i ∈ range T, (changes (x i) lo hi).card

/-- State just before row t is filled. The past runs can be read in
row order or in closed histories followed by the incoming histories. -/
private structure Pending (x : ℕ → ℤ) (lo hi G n : ℕ) (w : ℕ → ℕ) (t : ℕ)
    (rs : List (List Run)) (ds ps : List History) : Prop where
  valid : Rows x n rs
  time : rs.length = t
  area : (∑ i ∈ range t, w i) ≤ width rs.flatten
  count : rs.flatten.length ≤ census x lo hi t
  closed : Closed t ds
  front : Front x t lo hi G ps
  perm : rs.flatten.Perm (archive ds ++ prior ps)

/-- The invariant just after the current row has been filled. -/
private structure Filled (x : ℕ → ℤ) (lo hi G n : ℕ) (w : ℕ → ℕ) (t : ℕ)
    (rs : List (List Run)) (ds as : List History) : Prop where
  valid : Rows x n rs
  time : rs.length = t+1
  area : (∑ i ∈ range (t+1), w i) ≤ width rs.flatten
  count : rs.flatten.length ≤ census x lo hi (t+1)
  closed : Closed t ds
  front : Front x t lo hi G as
  endWidth : width (as.map History.now) ≤ hi-lo
  perm : rs.flatten.Perm (archive ds ++ archive as)

/-- Add one row and transpose its entries back into their chains. -/
private theorem Pending.add {rs ds ps} (p : Pending x lo hi G n w t rs ds ps)
    (s : Span (x t) lo hi G n (w t)) :
    ∃ rows closed live, Filled x lo hi G n w t rows closed live := by
  obtain ⟨as,f,v,a,z,e⟩ := s.sweep p.front
  refine ⟨rs ++ [as.map History.now],ds,as,?_,by simp [p.time],?_,?_,p.closed,f,z,?_⟩
  · intro l hl
    exact (List.mem_append.mp hl).elim (p.valid l) (v l)
  · rw [sum_range_succ]
    simpa [width] using Nat.add_le_add p.area a
  · unfold census
    rw [sum_range_succ]
    simpa [census] using Nat.add_le_add p.count f.count
  · simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    have prev := p.perm.trans (e.symm.append_left (archive ds))
    apply (prev.append_right _).trans
    rw [List.append_assoc]
    exact (archive_split as).symm.append_left _

/-- Transfer the histories through a tripling without yet recording
the new row. The already closed histories stay closed. -/
private theorem Filled.next {rs ds as} (p : Filled x lo hi G n w t rs ds as)
    (step : TripleStep (x t) (x (t+1))) :
    ∃ rows closed pending, Pending x lo hi G n w (t+1) rows closed pending := by
  obtain ⟨cs,ps,closed,f,_,e⟩ := p.front.move step
  refine ⟨rs,ds ++ cs,ps,p.valid,p.time,p.area,p.count,?_,f,?_⟩
  · intro a ha
    have h := (List.mem_append.mp ha).elim (p.closed a) (closed a)
    exact ⟨Nat.le_succ_of_le h.1,h.2⟩
  · have eq : archive (ds ++ cs) = archive ds ++ archive cs := by simp [archive]
    rw [eq, List.append_assoc]
    exact p.perm.trans (e.append_left _)

/-- The initial row needs no incoming marks. -/
private theorem trajectory (step : ∀ i < t, TripleStep (x i) (x (i+1)))
    (span : ∀ i ≤ t, Span (x i) lo hi G n (w i)) :
    ∃ rows closed live, Filled x lo hi G n w t rows closed live := by
  induction t with
  | zero =>
    have zero : Pending x lo hi G n w 0 [] [] [] :=
      ⟨by simp [Rows],rfl,by simp,by simp,by simp [Closed],
        ⟨by simp,by simp,by simp⟩,.nil⟩
    exact zero.add (span 0 le_rfl)
  | succ t ih =>
    obtain ⟨rs,ds,as,p⟩ := ih (fun i h => step i (by omega)) (fun i h => span i (by omega))
    obtain ⟨_,_,_,q⟩ := p.next (step t (by omega))
    exact q.add (span _ le_rfl)

/-- The only uncharged widths come from the final row. -/
private theorem terminal {rs ds as} (p : Filled x lo hi G n w t rs ds as) :
    (((ds ++ as).map History.life).map residual).sum ≤ hi-lo := by
  have zero : ((ds.map History.life).map residual).sum = 0 := by
    have h := p.closed
    clear p
    induction ds with
    | nil => rfl
    | cons a ds ih =>
      have small : residual a.life = 0 := ite_eq_right (not_lt.mpr (h a (by simp)).2)
      simp only [List.map_cons, List.sum_cons,small,zero_add]
      exact ih (fun z hz => h z (.tail _ hz))
  rw [List.map_append, List.map_append, List.sum_append, zero, zero_add]
  apply le_trans _ p.endWidth
  clear p
  induction as with
  | nil => exact le_rfl
  | cons a as ih =>
    change residual a.life + _ ≤ a.last + width (as.map History.now)
    have bound : residual a.life ≤ a.last := by
      unfold residual
      split
      · exact le_rfl
      · exact Nat.zero_le _
    exact Nat.add_le_add bound ih

/-- Count actual changes along a sequence of triplings. There are t+1
observations and t transitions. The lower bounds w can be zero away
from the part of the trajectory used to certify the area. -/
theorem trajectory_count {β q : ℝ} (hb : 0 < β) (hb1 : β < 1) (hq : 0 < q) :
    ∃ ρ c : ℝ, 0 < ρ ∧ 0 < c ∧
      ∀ (m t lo hi G n : ℕ) (x : ℕ → ℤ) (w : ℕ → ℕ),
      t < m → hi-lo ≤ m → (n : ℝ) ≤ ρ*m →
      (∀ i < t, TripleStep (x i) (x (i+1))) →
      (∀ i ≤ t, Span (x i) lo hi G n (w i)) →
      2*q*m*m ≤ ((∑ i ∈ range (t+1), w i : ℕ) : ℝ) →
      c * mass β m ≤ (census x lo hi (t+1) : ℝ) := by
  obtain ⟨ρ,c,hr,hc,count⟩ := strip_count hb hb1 hq
  refine ⟨ρ,c,hr,hc,?_⟩
  intro m t lo hi G n x w time fit edge step span area
  obtain ⟨rs,ds,as,p⟩ := trajectory step span
  have age : ∀ a ∈ ds ++ as, a.age ≤ t := fun a ha =>
    (List.mem_append.mp ha).elim (fun h => (p.closed a h).1)
      (fun h => (p.front.live a h).links.le_time)
  apply le_trans _ (Nat.cast_le.mpr p.count)
  apply count m n x rs ((ds ++ as).map History.life) (by omega) edge
    (by rw [p.time]; omega) p.valid _ _ _ ((terminal p).trans fit)
    (area.trans (Nat.cast_le.mpr p.area))
  · simpa [archive,Function.comp_def] using p.perm
  · intro l hl
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hl
    exact Nat.succ_pos _
  · intro l hl
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp hl
    exact Nat.succ_le_of_lt ((age a h).trans_lt time)

end Collatz.Triples
