module

public import Interchange.Grid

/-! Deterministic properties retained when conditioning on the next
larger block. Every smaller block is tested at its own boundaries.
All multiplier bounds refer to the same origin. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

def level : ℕ → ℕ
  | 0 => 4800
  | j+1 => span (level j)

theorem level_size (j : ℕ) : 4800+j ≤ level j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [level]
    have := span_lb (R := level j) (by omega)
    omega

theorem level_large (j : ℕ) : 4800 ≤ level j := by have := level_size j; omega

theorem level_dvd {i j : ℕ} (h : i ≤ j) : level i ∣ level j := by
  induction j,h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih => exact dvd_trans ih (dvd_mul_right (level j) (blocks (level j)))

def screen (j : ℕ) := screens (decide (j=0)) (level j) (level_large j)

theorem before {a b c d : Word} (h : a++b = c++d) (le : a.length ≤ c.length) :
    ∃ z, c = a++z ∧ b = z++d := by
  rcases List.append_eq_append_iff.mp h with e|⟨z,rfl,rfl⟩
  · exact e
  rw [List.length_append] at le
  have ez := List.eq_nil_of_length_eq_zero (show z.length = 0 by omega)
  exact ⟨[],by simp [ez],by simp [ez]⟩

def respects (i : ℕ) (x w : Word) :=
  ∀ u v z : Word, w = u ++ v ++ z → level (i+1) ∣ u.length →
    v.length = level (i+1) → (screen i).pass (x++u) v

theorem respects.append {i : ℕ} {x w y : Word} (a : respects i x w)
    (b : respects i (x++w) y) (l : level (i+1) ∣ w.length) :
    respects i x (w++y) := by
  intro u v z eq du len
  by_cases early : u.length < w.length
  · have d := Nat.le_of_dvd (Nat.sub_pos_of_lt early) (Nat.dvd_sub l du)
    obtain ⟨s,e,_⟩ := before eq.symm (by rw [List.length_append,len]; omega)
    exact a _ _ s e du len
  · rw [List.append_assoc u] at eq
    obtain ⟨s,rfl,e⟩ := before eq (by omega)
    have ds : level (i+1) ∣ s.length := by
      rw [List.length_append] at du
      simpa using Nat.dvd_sub du l
    rw [← List.append_assoc]
    exact b _ _ z (e.trans (List.append_assoc ..).symm) ds len

def stable (x w : Word) :=
  bounded 4800 x → bounded 4800 (x++w) ∧
    ∀ u v : Word, w = u++v → bounded 9600 (x++u)

theorem stable.append {x w y : Word} (a : stable x w) (b : stable (x++w) y) :
    stable x (w++y) := by
  intro start
  obtain ⟨endW,midW⟩ := a start
  obtain ⟨endY,midY⟩ := b endW
  rw [List.append_assoc] at endY
  refine ⟨endY,?_⟩
  intro u v eq
  rcases List.append_eq_append_iff.mp eq with ⟨z,rfl,e⟩|⟨z,e,_⟩
  · rw [← List.append_assoc]
    exact midY _ _ e
  · exact midW _ _ e

def quality (j : ℕ) (x w : Word) :=
  stable x w ∧ ∀ i < j, respects i x w

theorem stable_empty (x : Word) : stable x [] := by
  intro a
  refine ⟨by simpa,?_⟩
  intro u v e
  have h : u = [] := (List.append_eq_nil_iff.mp e.symm).1
  subst u
  exact bounded.add a (show bounded 4800 [] from slope_range (by simp))

theorem inherited {j : ℕ} {d : ℝ} {next : Word → Law} (s : Scale (level j) d next)
    (q : ∀ x w, (next x).ok w → quality j x w)
    (x : Word) (n : ℕ) (w : Word) (h : (Law.chain next x n).ok w) : quality j x w := by
  induction n generalizing x w with
  | zero =>
    change w = [] at h
    subst w
    refine ⟨stable_empty _,?_⟩
    intro i _ u v z eq _ len
    have := level_large (i+1)
    have bad := congrArg List.length eq
    simp only [List.length_nil,List.length_append] at bad
    omega
  | succ n ih =>
    obtain ⟨u,v,hu,hv,rfl⟩ := h
    obtain ⟨a,c⟩ := q _ _ hu
    obtain ⟨b,e⟩ := ih _ _ hv
    exact ⟨a.append b,fun i hi => (c i hi).append (e i hi)
      (by rw [(s.law x).len u hu]; exact level_dvd hi)⟩

theorem levels (j : ℕ) : ∃ d next, Scale (level j) d next ∧
    ∀ x w, (next x).ok w → quality j x w := by
  induction j with
  | zero =>
    refine ⟨_,_,initial_scale,?_⟩
    intro x w hw
    have len := (base_contract x).len w hw
    refine ⟨fun h => ⟨restored h len hw.2,?_⟩,by simp⟩
    rintro u v rfl
    rw [List.length_append] at len
    exact bounded.add h (show bounded 4800 u from slope_range (by omega))
  | succ j ih =>
    obtain ⟨d,next,s,q⟩ := ih
    refine ⟨_,_,(screen j).upgraded s,?_⟩
    intro x w hw
    have len : w.length = level (j+1) := (((screen j).upgraded s).law x).len _ hw
    obtain ⟨a,b⟩ := inherited s q x _ w hw.1
    refine ⟨a,?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
    · exact b _ l
    intro u v z e _ lv
    rw [e,List.length_append,List.length_append] at len
    have eu := List.eq_nil_of_length_eq_zero (show u.length = 0 by omega)
    have ez := List.eq_nil_of_length_eq_zero (show z.length = 0 by omega)
    subst u z
    simp at e
    subst v
    rw [List.append_nil]
    exact hw.2

end Collatz.Interchange
