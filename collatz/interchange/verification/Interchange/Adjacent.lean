module

public import Interchange.Tail

/-! Selection of the two endings. Minimize length first, then the
position sum. The second minimization replaces an entire sorting path
by its first step from a successful word of minimum rank. -/
@[expose] public section
namespace Collatz.Interchange

/-- The two caps control every prefix, including a cut in a piece 01. -/
def limited (R F : ℕ) (w : Word) :=
  tailWord w ∧ w.count true ≤ R ∧ w.count false ≤ F

theorem limited.take {R F : ℕ} {w : Word} (h : limited R F w) (i : ℕ) :
    limited R F (w.take i) := by
  have cmp (b : Bool) : (w.take i).count b ≤ w.count b := by
    have e := List.count_append (l₁ := w.take i) (l₂ := w.drop i) (a := b)
    rw [List.take_append_drop] at e
    omega
  exact ⟨tail_take h.1 i,(cmp _).trans h.2.1,(cmp _).trans h.2.2⟩

/-- Success is existential at this stage. All positive realizations
are tested before imposing any lookahead on a shorter prefix. -/
def success (stem w : Word) : Prop :=
  ∃ n, realizes n (stem ++ w) ∧ contact n (stem ++ w).length

private theorem minimum (P : Word → Prop) (f : Word → ℕ) (ex : ∃ w, P w) :
    ∃ w, P w ∧ ∀ v, P v → f w ≤ f v := by
  classical
  have h : ∃ i, ∃ w, P w ∧ f w = i := by
    obtain ⟨w,hw⟩ := ex
    exact ⟨_,w,hw,rfl⟩
  obtain ⟨w,hw,eq⟩ := Nat.find_spec h
  exact ⟨w,hw,fun v hv => eq.le.trans (Nat.find_min' h ⟨v,hv,rfl⟩)⟩

/-- A shortest success and a single failing neighbor. No monotonicity
under swaps is needed. The last clause excludes every shorter success. -/
theorem adjacent {R F : ℕ} {stem : Word}
    (yes : ∃ w, limited R F w ∧ success stem w)
    (no : ∀ r z, limited R F (repeated r [false,true] ++ zeros z) →
      ¬ success stem (repeated r [false,true] ++ zeros z)) :
    ∃ w v, limited R F w ∧ limited R F v ∧ edit w v ∧
      success stem w ∧ ¬ success stem v ∧
      (∀ u, limited R F u → success stem u → w.length ≤ u.length) := by
  obtain ⟨t,ht,least⟩ := minimum _ List.length yes
  obtain ⟨w,⟨⟨hw,sw⟩,len⟩,best⟩ := minimum
    (fun w => (limited R F w ∧ success stem w) ∧ w.length = t.length)
    rank ⟨t,ht,rfl⟩
  rcases move_or_sorted hw.1 with ⟨v,hv,e⟩ | ⟨r,z,rfl⟩
  · obtain ⟨l,a,b,lt,_⟩ := e.effect
    have cap : limited R F v := ⟨hv,a.le.trans hw.2.1,b.le.trans hw.2.2⟩
    exact ⟨w,v,hw,cap,e,sw,fun sv =>
      lt.not_ge (best v ⟨⟨cap,sv⟩,l.trans len⟩),
      fun u hu su => len.le.trans (least u ⟨hu,su⟩)⟩
  · exact False.elim (no _ _ hw sw)

theorem shortest_first {R F n : ℕ} {stem w : Word}
    (hw : limited R F w) (nonempty : w ≠ [])
    (least : ∀ u, limited R F u → success stem u → w.length ≤ u.length)
    (h : realizes n (stem ++ w)) (c : contact n (stem ++ w).length) :
    firstAt n (stem ++ w).length := by
  have pos := List.length_pos_iff.mpr nonempty
  let i := w.length-1
  have lt : i < w.length := by omega
  let p := stem ++ w.take i
  have hp : realizes n p := by
    have path : realizes n (p ++ w.drop i) := by
      simpa only [p,List.append_assoc,List.take_append_drop] using h
    exact (split_word.mp path).1
  have pe : (w.take i).length = i := by simp [Nat.min_eq_left lt.le]
  have len : (stem ++ w).length = p.length+1 := by
    simp only [p,List.length_append,pe]
    omega
  have no : ¬ contact n p.length := by
    intro hit
    exact lt.not_ge (pe ▸ least _ (hw.take i) ⟨n,hp,hit⟩)
  rw [len] at c ⊢
  exact first_of_previous c no

/-- Apply the uniform decision only on the successful side. On the other
side existential failure already excludes all lifts and earlier cuts. -/
theorem adjacent_decisions {R F : ℕ} {stem : Word}
    (yes : ∃ w, limited R F w ∧ success stem w)
    (no : ∀ r z, limited R F (repeated r [false,true] ++ zeros z) →
      ¬ success stem (repeated r [false,true] ++ zeros z))
    (uniform : ∀ w, limited R F w → success stem w →
      ∀ n, realizes n (stem ++ w) → contact n (stem ++ w).length)
    (visible : ∀ w, limited R F w →
      ∀ n, realizes n (stem ++ w) → observed n (stem ++ w).length) :
    ∃ w v, limited R F w ∧ limited R F v ∧ edit w v ∧
      (∀ n, realizes n (stem ++ w) → firstAt n (stem ++ w).length) ∧
      (∀ m, realizes m (stem ++ v) → noneThrough m (stem ++ v).length) := by
  obtain ⟨w,v,hw,hv,e,sw,nv,least⟩ := adjacent yes no
  have nonempty : w ≠ [] := by
    obtain ⟨p,q,rfl,_⟩ := e
    simp
  exact ⟨w,v,hw,hv,e,
    fun n h => shortest_first hw nonempty least h (uniform w hw sw n h),
    fun m h => no_earlier (visible v hv m h) (fun c => nv ⟨m,h,c⟩)⟩

end Collatz.Interchange
