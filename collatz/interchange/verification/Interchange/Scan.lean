module

public import Interchange.Tail

/-! A direct chronological reading of the complete returns in (1.3).
Positions count departed inputs from zero. The final lookahead tests
the last two possible overlaps without extending the tested word. -/
@[expose] public section
namespace Collatz.Interchange

/-- At position i use the next three bits, including the lookahead
when the tested word has fewer than three bits left. -/
def mark (w : Word) (i : ℕ) := ((w ++ lead).drop i).take 3 = lead

/-- Before the next entrance the only occurrences must be the r
consecutive copies at the beginning. The strict length inequality
keeps the following copy from joining this group. -/
def scans (w : Word) (r : ℕ) :=
  3*r < w.length ∧ ∀ i < w.length, mark w i ↔ ∃ j < r, i = 3*j

theorem mark_end (w : Word) : mark w w.length := by
  simp [mark,lead]

private def clearOfMarks (w : Word) := ∀ i < w.length, ¬ mark w i

private theorem clear_cons (b : Bool) (w : Word) :
    clearOfMarks (b::w) ↔ ¬ mark (b::w) 0 ∧ clearOfMarks w := by
  constructor
  · intro h
    exact ⟨h 0 (by simp),fun i hi => h (i+1) (by simpa using hi)⟩
  · rintro ⟨a,h⟩ (_|i) l
    · exact a
    · exact h i (by simpa using l)

private theorem tail_clear {w : Word} (h : tailWord w) : clearOfMarks w := by
  have aux : clearOfMarks w ∧ ∃ t, w ++ lead = false::t := by
    refine tail_induction (P := fun u => clearOfMarks u ∧ ∃ t, u ++ lead = false::t)
      ?_ ?_ ?_ h
    · exact ⟨by simp [clearOfMarks],_,rfl⟩
    · rintro u _ ⟨c,t,e⟩
      refine ⟨(clear_cons ..).mpr ⟨?_,c⟩,_,rfl⟩
      change ((false::(u ++ lead)).take 3 ≠ lead)
      rw [e]; simp [lead]
    · rintro u _ ⟨c,t,e⟩
      refine ⟨(clear_cons ..).mpr ⟨?_,(clear_cons ..).mpr ⟨?_,c⟩⟩,_,rfl⟩
      · change ((false::true::(u ++ lead)).take 3 ≠ lead)
        rw [e]; simp [lead]
      · simp [mark,lead]
  exact aux.1

/-- In a stretch free of 011, after the initial ones each zero
takes either no one or exactly one with it. -/
private theorem exit_iff (w : Word) :
    clearOfMarks w ↔ ∃ a t, tailWord t ∧ w = ones a ++ t := by
  constructor
  · intro h
    induction w with
    | nil => exact ⟨0,[],tail_nil,rfl⟩
    | cons b w ih =>
      obtain ⟨n,c⟩ := (clear_cons ..).mp h
      obtain ⟨a,t,f,rfl⟩ := ih c
      cases b with
      | true => exact ⟨a+1,t,f,by simp [ones,List.replicate_succ]⟩
      | false =>
        match a with
        | 0 => exact ⟨0,_,tail_zero f,rfl⟩
        | 1 => exact ⟨0,_,tail_pair f,rfl⟩
        | _+2 => exact False.elim (n rfl)
  · rintro ⟨a,t,f,rfl⟩
    induction a with
    | zero => exact tail_clear f
    | succ a ih =>
      change clearOfMarks (true::(ones a ++ t))
      exact (clear_cons ..).mpr ⟨by simp [mark,lead],ih⟩

private theorem scan_step (w : Word) (r : ℕ) :
    scans (lead ++ w) (r+1) ↔ scans w r := by
  have len : (lead ++ w).length = 3+w.length := by simp [lead]; omega
  constructor
  · rintro ⟨l,h⟩
    refine ⟨by omega,fun i hi => ?_⟩
    have e := h (i+3) (by omega)
    change mark w i ↔ _ at e
    rw [e]
    constructor
    · rintro ⟨j,hj,d⟩
      exact ⟨j-1,by omega,by omega⟩
    · rintro ⟨j,hj,d⟩
      exact ⟨j+1,by omega,by omega⟩
  · rintro ⟨l,h⟩
    refine ⟨by omega,fun i hi => ?_⟩
    match i with
    | 0 => exact iff_of_true rfl ⟨0,by omega,rfl⟩
    | 1 => exact iff_of_false (by simp [mark,lead]) (by rintro ⟨j,_,e⟩; omega)
    | 2 => exact iff_of_false (by simp [mark,lead]) (by rintro ⟨j,_,e⟩; omega)
    | i+3 =>
      change mark w i ↔ _
      rw [h i (by omega)]
      constructor
      · rintro ⟨j,hj,d⟩
        exact ⟨j+1,by omega,by omega⟩
      · rintro ⟨j,hj,d⟩
        exact ⟨j-1,by omega,by omega⟩

private theorem scan_iff (w : Word) (r : ℕ) :
    scans w r ↔ ∃ a t, tailWord t ∧ ones a ++ t ≠ [] ∧
      w = repeated r lead ++ ones a ++ t := by
  induction r generalizing w with
  | zero =>
    have e : scans w 0 ↔ w ≠ [] ∧ clearOfMarks w := by
      simp [scans,clearOfMarks,List.length_pos_iff]
    rw [e,exit_iff]
    constructor
    · rintro ⟨ne,a,t,f,rfl⟩
      exact ⟨a,t,f,ne,rfl⟩
    · rintro ⟨a,t,f,ne,rfl⟩
      exact ⟨ne,a,t,f,rfl⟩
  | succ r ih =>
    constructor
    · intro h
      have l := h.1
      have first := (h.2 0 (by omega)).mpr ⟨0,by omega,rfl⟩
      have eq : w = lead ++ w.drop 3 := by
        have lead_eq : w.take 3 = lead := by
          simpa [mark,List.take_append_of_le_length (show 3 ≤ w.length by omega)] using first
        rw [← lead_eq,List.take_append_drop]
      obtain ⟨a,t,f,ne,v⟩ := (ih _).mp ((scan_step _ _).mp (eq ▸ h))
      exact ⟨a,t,f,ne,by rw [eq,v]; simp [repeated,List.replicate_succ]⟩
    · rintro ⟨a,t,f,ne,rfl⟩
      have s := (ih (repeated r lead ++ ones a ++ t)).mpr ⟨a,t,f,ne,rfl⟩
      simpa [repeated,List.replicate_succ] using (scan_step _ _).mpr s

/-- The formula for a full return is equivalent to scanning every
possible starting position. A final mark at the endpoint follows from
mark_end, regardless of the parity preceding the lookahead. -/
theorem full_iff_scan (w : Word) : full w ↔ ∃ r > 0, scans w r := by
  simp only [full,scan_iff]
  constructor
  · rintro ⟨r,a,t,p,h,ne,e⟩
    exact ⟨r,p,a,t,h,ne,e⟩
  · rintro ⟨r,p,a,t,h,ne,e⟩
    exact ⟨r,a,t,p,h,ne,e⟩

end Collatz.Interchange
