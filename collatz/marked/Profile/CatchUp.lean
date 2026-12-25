import Profile.Extend
import Profile.Tracking

/-!
# Discrepancies during a conditioned extension

Keep the old grid fixed while appending bits. At each intermediate
time watch the old cuts and the current end. Both newly appended
bits may agree. When they differ, the word with fewer ones gets the
additional one. Thus the current gap can shrink but cannot grow.

At the end of one full block the watched times contain the new grid.
The old and new bad-event probabilities can therefore be compared even
though the two final counts need no longer differ by their old gap.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile.Given
open MathFind.Bridge Collatz.Profile.Finite
open scoped Classical

/-- All recorded times through t, plus the *current* word ends.
For t below the first full block this includes the short initial cut. -/
def watch (d t v : ℕ) (p : Pair) : ℝ :=
  if (∃ j ≤ t, d ∣ t-j ∧ apart p j v) ∨
    ones p.1 + v < ones p.2 ∨ ones p.2 + v < ones p.1 then 1 else 0

/-- The extra observation duplicates a grid time at the start. -/
theorem watch_start {d t v : ℕ} (p : Pair) (hp : p ∈ space t ×ˢ space t) :
    watch d t v p ≤ cutEvent d t v p := by
  unfold watch cutEvent
  split
  next h =>
    suffices ∃ j ≤ t, d ∣ t-j ∧ apart p j v by rw [ite_eq_left this]
    rcases h with h|h
    · exact h
    · refine ⟨t,le_rfl,by simp,?_⟩
      simpa only [apart,List.take_of_length_le (show p.1.length = t from hp.1).le,
        List.take_of_length_le (show p.2.length = t from hp.2).le] using h
  next => split <;> norm_num

/-- The only new grid time is t+d. At the end of the extension
both words have this length, so the extra observation captures it. -/
theorem watch_end {d t v : ℕ} (p : Pair) (hp : p ∈ space (t+d) ×ˢ space (t+d)) :
    cutEvent d (t+d) v p ≤ watch d t v p := by
  unfold cutEvent watch
  split
  next h =>
    obtain ⟨j,hj,hdiv,ha⟩ := h
    suffices (∃ j ≤ t, d ∣ t-j ∧ apart p j v) ∨
        ones p.1 + v < ones p.2 ∨ ones p.2 + v < ones p.1 by rw [ite_eq_left this]
    by_cases hj' : j ≤ t
    · rw [show t+d-j=t-j+d by omega] at hdiv
      exact Or.inl ⟨j,hj',(Nat.dvd_add_iff_left (dvd_refl _)).mpr hdiv,ha⟩
    · have he : j = t+d := by
        by_contra hn
        have := Nat.le_of_dvd (by omega : 0 < t+d-j) hdiv
        omega
      subst j
      right
      simpa only [apart,List.take_of_length_le (show p.1.length = t+d from hp.1).le,
        List.take_of_length_le (show p.2.length = t+d from hp.2).le] using ha
  next => split <;> norm_num

/-- A deterministic bit update is safe if a lone one goes to the
lagging word. The old grid needs no arithmetic, since all its
observations are on the unchanged parts of the words. -/
private theorem allowed {d t v : ℕ} (p : Pair) (h₁ : t ≤ p.1.length) (h₂ : t ≤ p.2.length)
    (a b : Bool) (ha : a = true → b = false → ones p.1 < ones p.2)
    (hb : b = true → a = false → ones p.2 < ones p.1) :
    watch d t v (p.1++[a],p.2++[b]) ≤ watch d t v p := by
  unfold watch
  split
  next h =>
    suffices (∃ j ≤ t, d ∣ t-j ∧ apart p j v) ∨
        ones p.1 + v < ones p.2 ∨ ones p.2 + v < ones p.1 by rw [ite_eq_left this]
    rcases h with ⟨j,hj,hd,hu⟩|hu
    · left
      refine ⟨j,hj,hd,?_⟩
      simpa only [apart,List.take_append_of_le_length (hj.trans h₁),
        List.take_append_of_le_length (hj.trans h₂)] using hu
    · right
      cases a <;> cases b <;> simp only [ones_append,ones] at hu <;> simp at ha hb <;> omega
  next => split <;> norm_num

/-- Weighted inequality for a single paired draw. In case of equal
thresholds the off-diagonal term has zero mass. A strict order of the
thresholds guarantees the opposite strict order of the old counts. -/
theorem tick_watch {d k m t v s : ℕ} (ht : t ≤ s) (hs : s < k) (p : Pair)
    (hp : p ∈ space s ×ˢ space s) :
    tickPair k m s (watch d t v) p ≤ watch d t v p := by
  have h₁ := ht.trans (show p.1.length = s from hp.1).ge
  have h₂ := ht.trans (show p.2.length = s from hp.2).ge
  have ha := draw_bounds k m s (ones p.1)
  have hb := draw_bounds k m s (ones p.2)
  -- A shared zero or a shared one costs nothing regardless of
  -- the order of the thresholds. Prepare these two bounds once.
  have h₀ : watch d t v (p.1++[false],p.2++[false]) ≤ watch d t v p :=
    allowed p h₁ h₂ _ _ (by simp) (by simp)
  have h₃ : watch d t v (p.1++[true],p.2++[true]) ≤ watch d t v p :=
    allowed p h₁ h₂ _ _ (by simp) (by simp)
  unfold tickPair paired
  split
  next h =>
    have h₀' := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hb.2)
    have h₃' := mul_le_mul_of_nonneg_left h₃ ha.1
    -- With equal thresholds both unequal outcomes disappear.
    -- Otherwise a strict inequality also orders the old counts,
    -- even if clipping was active in one of the two thresholds.
    rcases h.eq_or_lt with he|hl
    · rw [he] at h₃' ⊢
      linarith only [h₀',h₃']
    · have hi : ones p.2 < ones p.1 := by
        by_contra hn
        exact hl.not_ge (draw_mono hs m (not_lt.mp hn))
      have h₁' : watch d t v (p.1++[false],p.2++[true]) ≤ watch d t v p :=
        allowed p h₁ h₂ _ _ (by simp) (fun _ _ => hi)
      linarith only [h₀',h₃',mul_le_mul_of_nonneg_left h₁' (sub_nonneg.mpr hl.le)]
  next h =>
    -- Reversing the threshold order reverses the only possible
    -- unequal outcome. The common one now has the second weight.
    have hi : ones p.1 < ones p.2 := by
      by_contra hn
      exact h (draw_mono hs m (not_lt.mp hn))
    have h₂' : watch d t v (p.1++[true],p.2++[false]) ≤ watch d t v p :=
      allowed p h₁ h₂ _ _ (fun _ _ => hi) (by simp)
    linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ha.2),
      mul_le_mul_of_nonneg_left h₃ hb.1,mul_le_mul_of_nonneg_left h₂' (sub_nonneg.mpr (not_le.mp h).le)]

/-- The probability of a large discrepancy on the extended grid is
at most its old probability. This is before matching the true tree law. -/
theorem extend_cuts {d t k m : ℕ} {x : ℤ} {J : Form Pair} (h : JointAt k m t x J)
    (ht : t+d ≤ k) (v : ℕ) :
    extend k m t J d (cutEvent d (t+d) v) ≤ J (cutEvent d t v) := by
  have hw (i : ℕ) (hi : t+i ≤ k) :
      extend k m t J i (watch d t v) ≤ J (cutEvent d t v) := by
    induction i with
    | zero => exact h.pos.mono watch_start
    | succ i ih =>
      have hs : t+i < k := by omega
      exact ((extend_on h i).mono (tick_watch (Nat.le_add_right _ _) hs)).trans (ih hs.le)
  exact ((extend_on h d).mono watch_end).trans (hw d ht)

end Collatz.Profile.Given
