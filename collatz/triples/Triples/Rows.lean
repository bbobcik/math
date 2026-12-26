module

public import Triples.SelectedRuns
import Mathlib.Tactic.Linarith

/-!
# Disjoint charges on a single row (Section 5)

A row here is a consecutive list of runs, each labelled by the number of
links followed into it. Only the two actual marks of each run are used.
The highest old run need not have another old run above it. In an
interior strip this costs one unmatched run per row.
-/

@[expose] public section
namespace Collatz.Triples

/-- A run occurrence carries its present width and its observed age. -/
structure Run where
  width : ℕ
  age : ℕ

/-- The lower cut of the first run is b. The next run begins at its
upper cut, so splitting the list never counts a position twice. -/
def Row (x : ℕ → ℤ) (t : ℕ) : ℕ → List Run → Prop
  | _, [] => True
  | b, r :: rs => ConstantRun (x t) b r.width ∧ Age x (b+r.width) t r.age ∧
      Row x t (b+r.width) rs

/-- Width of an interval, in bits. -/
def width (rs : List Run) : ℕ := (rs.map Run.width).sum

/-- Charge the full length of just the runs shorter than the cutoff. -/
noncomputable def short (B : ℝ) (rs : List Run) : ℕ :=
  (rs.map fun r => if (r.width : ℝ) < B then r.width else 0).sum

/-- Select the long runs in a consecutive list. The free offset v is
needed for induction since the next run starts further up the word. -/
theorem Row.select {x : ℕ → ℤ} {t c v : ℕ} {rs : List Run}
    (row : Row x t (c+v) rs) (B : ℝ) :
    ∃ runs, Selected (x t) c (v+width rs) v runs ∧
      (∀ r ∈ runs, B ≤ (r.2 : ℝ)) ∧ occupied runs + short B rs = width rs := by
  induction rs generalizing v with
  | nil => exact ⟨[], Nat.le_refl _, by simp, rfl⟩
  | cons r rs ih =>
    obtain ⟨constant, _, tail⟩ := row
    rw [Nat.add_assoc] at tail
    obtain ⟨runs, sel, large, len⟩ := ih tail
    have e : v + width (r :: rs) = v + r.width + width rs := by
      simp [width, Nat.add_assoc]
    rw [e]
    by_cases small : (r.width : ℝ) < B
    · -- Leaving the first run unselected extends the initial free gap.
      refine ⟨runs, ?_, large, ?_⟩
      · cases runs with
        | nil => simp only [Selected] at sel ⊢; omega
        | cons p tail =>
          obtain ⟨i,g⟩ := p
          obtain ⟨le, rest⟩ := sel
          exact ⟨by omega, rest⟩
      · simp [short, width, small] at len ⊢
        omega
    · refine ⟨(v,r.width) :: runs, ⟨le_rfl, constant, sel⟩, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | mem
        · exact le_of_not_gt small
        · exact large p mem
      · simp [occupied, short, width, small] at len ⊢
        omega

/-- Accumulated charge for a row. A young run pays ε times its width.
Each short run pays its width as well, regardless of age. -/
noncomputable def charge (ε δ : ℝ) (h : ℕ) (rs : List Run) : ℝ :=
  (short (δ*h) rs : ℝ) + ε * width (rs.filter fun r => decide (r.age < h))

/-- Number of runs that have followed at least h links. -/
def countOld (h : ℕ) (rs : List Run) : ℕ :=
  (rs.filter fun r => decide (h ≤ r.age)).length

/-- Both parts of the charge are nonnegative, so a boundary run may be discarded in a lower bound. -/
private theorem charge_nonneg {ε : ℝ} (he : 0 < ε) (δ : ℝ) (h : ℕ) (rs : List Run) :
    0 ≤ charge ε δ h rs := by
  unfold charge
  positivity

/-- Split a row at a prescribed boundary and add the charges of the two disjoint
pieces. -/
private theorem charge_append (ε δ : ℝ) (h : ℕ) (p q : List Run) :
    charge ε δ h (p ++ q) = charge ε δ h p + charge ε δ h q := by
  simp [charge, short, width, mul_add]
  ring

/-- Cut immediately before the first old run. This gives both the
intervening young interval and the exact number of remaining old runs. -/
private theorem first_old {h : ℕ} {rs : List Run} (pos : 0 < countOld h rs) :
    ∃ p r q, rs = p ++ r :: q ∧ (∀ s ∈ p, s.age < h) ∧ h ≤ r.age ∧
      countOld h rs = countOld h q + 1 := by
  induction rs with
  | nil => simp [countOld] at pos
  | cons r rs ih =>
    by_cases old : h ≤ r.age
    · exact ⟨[], r, rs, rfl, by simp, old, by simp [countOld, old]⟩
    have e : countOld h (r :: rs) = countOld h rs := by simp [countOld, old]
    obtain ⟨p, s, q, eq, young, age, cnt⟩ := ih (e ▸ pos)
    exact ⟨r :: p, s, q, by simp [eq], by simpa [Nat.lt_of_not_ge old] using young, age, e.trans cnt⟩

/-- Splitting a row preserves the exact cut at the join. -/
theorem Row.split {x : ℕ → ℤ} {t c : ℕ} {p q : List Run} (row : Row x t c (p ++ q)) :
    Row x t c p ∧ Row x t (c + width p) q := by
  induction p generalizing c with
  | nil => simpa [Row, width] using row
  | cons r p ih =>
    obtain ⟨a,b,tail⟩ := row
    obtain ⟨u,v⟩ := ih tail
    exact ⟨⟨a,b,u⟩, by simpa [width, Nat.add_assoc] using v⟩

/-- For an interval that starts immediately after an old run, each
further old run gives a distinct charge to the preceding gap. With no
old run below the interval we lose at most the first such charge.
If the word ends at the top cut, the final gap pays for that one too. -/
theorem row_age {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∃ H : ℕ, ∀ h ≥ H, ∀ (x : ℕ → ℤ) (t b : ℕ) (rs : List Run), Row x t b rs →
      ∀ loss : ℝ, 0 ≤ loss → (1 ≤ loss ∨ upper (x t) (b + width rs) = 0) →
      (h : ℝ) * countOld h rs ≤ charge ε δ h rs + h * loss := by
  obtain ⟨H, gap⟩ := selected_age he hd
  refine ⟨H, ?_⟩
  intro h hh x t
  -- Induct on the number of old runs still to be visited, retaining
  -- the age at the preceding cut. Young runs are consumed in one block.
  -- Once an old run fixes the left boundary, each subsequent old run closes one
  -- interval. Induct on the number of such right boundaries.
  have after : ∀ n : ℕ, ∀ b j rs, countOld h rs = n → Age x b t j → h ≤ j →
      Row x t b rs → ∀ loss : ℝ, 0 ≤ loss →
      (1 ≤ loss ∨ upper (x t) (b + width rs) = 0) →
      (h : ℝ) * (n+1 : ℝ) ≤ charge ε δ h rs + h * loss := by
    intro n
    induction n with
    | zero =>
      intro b j rs none before old row loss hl top
      rw [Nat.cast_zero, zero_add, mul_one]
      rcases top with big | clean
      · nlinarith [charge_nonneg he δ h rs, Nat.cast_nonneg (α := ℝ) h]
      -- A virtual run of zeros begins at the top cut. Its rounded
      -- upper coefficient is zero, divisible by every power of three.
      have up : upper (x t) (b+width rs+1) = 0 := by rw [upper_add, clean]; simp
      have con : ConstantRun (x t) (b+width rs) 1 := by
        simp [ConstantRun, clean]
      have dv : (3 : ℤ)^h ∣ rounded (x t) (b+width rs+1) := by
        simp [rounded, up, clean]
      have atZero : Row x t (b+0) rs := row
      obtain ⟨runs, sel, large, len⟩ := atZero.select (δ*h)
      rw [Nat.zero_add] at sel
      have paid := gap h hh x t b (width rs) 1 j runs before old dv con sel large
      rw [show width rs - occupied runs = short (δ*h) rs by omega] at paid
      have all : rs.filter (fun s => decide (s.age < h)) = rs := by
        apply List.filter_eq_self.mpr
        intro s hs
        by_contra e
        have mem : s ∈ rs.filter (fun r => decide (h ≤ r.age)) :=
          List.mem_filter.mpr ⟨hs, by simp at e; simpa using e⟩
        unfold countOld at none
        rw [List.length_eq_zero_iff.mp none] at mem
        simp at mem
      apply le_trans _ (le_add_of_nonneg_right (by positivity))
      simpa [charge, all] using paid
    | succ n ih =>
      intro b j rs cnt before old row loss hl top
      obtain ⟨p, r, q, eq, young, age, rest⟩ := first_old (h := h) (rs := rs) (by omega)
      subst rs
      obtain ⟨initial, con, high, tail⟩ := row.split
      have atZero : Row x t (b+0) p := initial
      obtain ⟨runs, sel, large, len⟩ := atZero.select (δ*h)
      rw [Nat.zero_add] at sel
      have paid := gap h hh x t b (width p) r.width j runs before old
        (dvd_trans (pow_dvd_pow _ age) high.divides.2) con sel large
      rw [show width p - occupied runs = short (δ*h) p by omega] at paid
      have ppaid : (h : ℝ) ≤ charge ε δ h p := by
        have all : p.filter (fun s => decide (s.age < h)) = p :=
          List.filter_eq_self.mpr fun s hs => decide_eq_true (young s hs)
        simpa [charge, all] using paid
      have next := ih _ _ q (by omega) high age tail loss hl (by
        simpa [width, Nat.add_assoc] using top)
      rw [charge_append, show r :: q = [r] ++ q by rfl, charge_append, Nat.cast_succ]
      linarith [charge_nonneg he δ h [r]]
  intro b rs row loss hl top
  by_cases empty : countOld h rs = 0
  · rw [empty, Nat.cast_zero, mul_zero]
    exact add_nonneg (charge_nonneg he δ h rs) (by positivity)
  -- The first old run has no left partner. Set it aside and apply the interval
  -- estimate only to the remaining old runs.
  obtain ⟨p, r, q, eq, _, age, rest⟩ := first_old (Nat.pos_of_ne_zero empty)
  subst rs
  obtain ⟨_, _, high, tail⟩ := row.split
  have next := after _ _ _ q rfl high age tail loss hl (by
    simpa [width, Nat.add_assoc] using top)
  rw [rest, Nat.cast_succ, charge_append, show r :: q = [r] ++ q by rfl, charge_append]
  linarith [charge_nonneg he δ h p, charge_nonneg he δ h [r]]

end Collatz.Triples
