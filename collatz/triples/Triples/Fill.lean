module

public import Triples.Front

/-!
# Filling the gaps between surviving chains (Section 5)

Sweep upwards from a marked position to the next one. If its upper
cut is already occupied we must use that history. Otherwise we insert
a new chain. The sweep ends at the highest mark and leaves no pending
histories. Thus none of the incoming charges are lost or duplicated.
-/

@[expose] public section
namespace Collatz.Triples

variable {x : ℕ → ℤ} {t b d c G : ℕ} {ps : List History}

/-- Extract at most one incoming history, or start a fresh one. -/
private theorem take_cut (f : Front x t b d G ps) (adj : Neighbors (x t) b c)
    (le : c ≤ d) (size : c-b ≤ G) :
    ∃ a qs, Front x t b d G (a :: qs) ∧ a.cut = c ∧
      (prior (a :: qs)).Perm (prior ps) := by
  by_cases h : c ∈ ps.map History.cut
  · obtain ⟨a, ha, e⟩ := List.mem_map.mp h
    obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp ha
    have p : (a :: (l ++ r)).Perm ps := eq.symm ▸ List.perm_middle.symm
    exact ⟨a, l ++ r, ⟨fun z hz => f.live z (p.subset hz),
      fun z hz => f.small z (p.subset hz), (p.map History.cut).nodup_iff.mpr f.unique⟩,
      e, (p.map History.before).flatten⟩
  · have lt := adj.lt
    have active : Active x t b d (fresh c (c-b)) := by
      refine ⟨by simp only [fresh]; omega, le, Nat.sub_le _ _, ?_, Age.start adj.right⟩
      simpa only [fresh, Nat.sub_sub_self lt.le] using adj
    refine ⟨fresh c (c-b), ps, ⟨?_, ?_, List.nodup_cons.mpr ⟨h,f.unique⟩⟩, rfl, ?_⟩
    · exact List.forall_mem_cons.mpr ⟨active, f.live⟩
    · exact List.forall_mem_cons.mpr ⟨by simpa [fresh] using size, f.small⟩
    · simp [prior, History.before, fresh_runs]

/-- Every remaining history begins at or above the new lower bound.
It cannot straddle the mark c. -/
private theorem tail_front {a : History} (f : Front x t b d G (a :: ps))
    (adj : Neighbors (x t) b c) (e : a.cut = c) : Front x t c d G ps := by
  obtain ⟨ne,nd⟩ := List.nodup_cons.mp f.unique
  refine ⟨?_, fun z hz => f.small z (.tail _ hz), nd⟩
  intro z hz
  have act := f.live z (.tail _ hz)
  have diff : z.cut ≠ c := fun eq => ne (List.mem_map.mpr ⟨z,hz,eq.trans e.symm⟩)
  have start := act.start
  have lt := act.adjacent.lt
  have big : c < z.cut := by
    by_contra! h
    exact adj.gap _ (by omega) (by omega) act.adjacent.right
  refine { act with start := ?_ }
  by_contra! h
  exact act.adjacent.gap c (by omega) big adj.right

/-- Fill one marked interval. The output has its true total width
and carries exactly the multiset of previously observed occurrences. -/
theorem Front.fill {b : ℕ} {ps : List History} (f : Front x t b d G ps) (left : Mark (x t) b)
    (right : Mark (x t) d) (le : b ≤ d)
    (bound : ∀ l u, b ≤ l → u ≤ d → Neighbors (x t) l u → u-l ≤ G) :
    ∃ out, Front x t b d G out ∧ Row x t b (out.map History.now) ∧
      width (out.map History.now) = d-b ∧ (prior out).Perm (prior ps) := by
  classical
  by_cases eq : b = d
  · cases ps with
    | nil => exact ⟨[], f, trivial, by simp [width,eq], .nil⟩
    | cons a ps =>
      have act := f.live a (by simp)
      have := act.adjacent.lt
      have := act.start
      have := act.stop
      omega
  have ex : ∃ i, b < i ∧ Mark (x t) i := ⟨d, by omega, right⟩
  -- The right endpoint guarantees a next cut. Choosing the least one ensures that the
  -- whole intervening run is constant.
  let c := Nat.find ex
  obtain ⟨lt, mc⟩ : b < c ∧ Mark (x t) c := Nat.find_spec ex
  have cd : c ≤ d := Nat.find_min' ex ⟨by omega,right⟩
  have adj : Neighbors (x t) b c :=
    ⟨left,mc,lt,fun i h k m => Nat.find_min ex k ⟨h,m⟩⟩
  -- Remove the history ending at this cut before recursing. The permutation records
  -- that this operation neither loses nor duplicates a history.
  obtain ⟨a,qs,front,e,p⟩ := take_cut f adj cd (bound _ _ le_rfl cd adj)
  obtain ⟨rs,rest,row,w,perm⟩ := (tail_front front adj e).fill mc right cd
    (fun l u h => bound l u (by omega))
  have act := front.live a (by simp)
  have n := act.adjacent
  rw [e] at n
  have room := act.room
  have same := adj.unique n
  have len : b + a.last = c := by omega
  refine ⟨a :: rs, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine List.forall_mem_cons.mpr ⟨act, fun z hz => ?_⟩
    have zact := rest.live z hz
    have := zact.start
    exact { zact with start := by omega }
  · exact List.forall_mem_cons.mpr ⟨front.small _ (by simp),rest.small⟩
  · refine List.nodup_cons.mpr ⟨?_,rest.unique⟩
    intro mem
    obtain ⟨z,hz,eqz⟩ := List.mem_map.mp mem
    have zact := rest.live z hz
    have := zact.start
    have := zact.adjacent.lt
    omega
  · have constant := adj.linked.bottom.2
    have := left.1
    rw [show b-1+1 = b by omega, show c-b = a.last by omega] at constant
    have links := act.links
    rw [e] at links
    simp only [List.map_cons, Row, History.now, len]
    exact ⟨constant, links, row⟩
  · change a.now.width + width (rs.map History.now) = _
    simp only [History.now, w]
    omega
  · exact (perm.append_left a.before).trans p
termination_by d-b
decreasing_by omega

end Collatz.Triples
