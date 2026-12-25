import Profile.Proposal

/-!
# Deterministic tracking of discrepancies

We track all grid cuts, including the end of the word. Appending a
common block preserves the old discrepancies and copies the last one
to the new cut. Replacing the first word by another with the same grid
counts also preserves them. These two observations let us pay for a
failed adjustment only when its new horizon exceeds the threshold.

Inside a block, either count can increase by at most the length of the
block. Comparing with the *next* cut also covers the short initial block.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open MathFind.Bridge Collatz.Profile.Finite
open scoped Classical

/-- Prefix counts differ by strictly more than u. Writing the two
inequalities avoids truncated subtraction on natural numbers. -/
def apart (p : Pair) (j u : ℕ) : Prop :=
  ones (p.1.take j) + u < ones (p.2.take j) ∨ ones (p.2.take j) + u < ones (p.1.take j)

/-- Use a signed difference to compare two cuts. The two counts may
be in either order. The sign matters for detecting a changed increment. -/
def gap (p : Pair) (j : ℕ) : ℤ :=
  (ones (p.1.take j) : ℤ) - ones (p.2.take j)

/-- In addition to a large discrepancy, remember any *change* of gap
across a full block ending after u. This extra event gives eventual
agreement of block totals in the infinite-path argument. It says
nothing about the positions of ones within such a block. -/
def gridBad (d u : ℕ) (p : Pair) (j : ℕ) : Prop :=
  apart p j u ∨ (d ≤ j ∧ u < j ∧ gap p (j-d) ≠ gap p j)

/-- The grid contains the initial short cut and the final cut. A short
initial interval is excluded from the comparison of block increments. -/
def gridEvent (d k u : ℕ) (p : Pair) : ℝ :=
  if ∃ j ≤ k, d ∣ k-j ∧ gridBad d u p j then 1 else 0

/-- For a fixed final total we need only the count discrepancy at
each cut. Block increments may change as unequal counts catch up. -/
def cutEvent (d k u : ℕ) (p : Pair) : ℝ :=
  if ∃ j ≤ k, d ∣ k-j ∧ apart p j u then 1 else 0

/-- The actual event of interest reads every time from zero to k. -/
def event (k u : ℕ) (p : Pair) : ℝ :=
  if ∃ j ≤ k, apart p j u then 1 else 0

/-- No running count can exceed the number of bits read. -/
theorem prefix_le (w : Word) (j : ℕ) : ones (w.take j) ≤ j := by
  have h := High.ones_le_length (w.take j)
  rw [List.length_take] at h
  exact h.trans (min_le_left _ _)

/-- The grid event is impossible for a threshold at least the horizon.
This observation eliminates all early adjustments from the tail bound. -/
theorem impossible {k u : ℕ} (d : ℕ) (hu : k ≤ u) (p : Pair) : gridEvent d k u p = 0 := by
  apply ite_eq_right
  rintro ⟨j,hj,_,ha⟩
  have h := prefix_le p.1 j
  have h' := prefix_le p.2 j
  unfold gridBad apart at ha
  omega

/-- Keep the adjusted first word and the proposed second word. -/
def keep (z : (Pair × Word) × Word) : Pair := (z.2, (shared z.1).2)

/-- A successful label match preserves the count at each old cut and
at the new end. One mismatch might change the entire prefix, so no
estimate on individual bits is inferred here. -/
theorem preserve {d k : ℕ} (u : ℕ) (p : Pair × Word) (hp : p ∈ sample k d)
    (w : Word) (he : Agree d (k+d) (shared p).1 w) :
    gridEvent d (k+d) u (keep (p,w)) ≤ gridEvent d k u p.1 := by
  have h₁ : p.1.1.length = k := hp.1.1
  have h₂ : p.1.2.length = k := hp.1.2
  have hv : p.2.length = d := hp.2
  -- At an old grid cut the label match gives the proposed first
  -- count, and the common suffix has no effect on either word.
  have old (j : ℕ) (hj : j ≤ k) (hd : d ∣ k-j) :
      gap (keep (p,w)) j = gap p.1 j := by
    have hh : d ∣ k+d-j := by
      rw [show k+d-j = k-j+d by omega]
      exact dvd_add hd (dvd_refl _)
    change (ones (w.take j) : ℤ) - ones ((p.1.2++p.2).take j) = _
    rw [← he j (by omega) hh]
    simp only [shared,List.take_append_of_le_length (by omega : j ≤ p.1.1.length),
      List.take_append_of_le_length (by omega : j ≤ p.1.2.length)]
    rfl
  -- At the new cut the same number is added on both sides. The
  -- signed gap is copied exactly, so the last block cannot fail.
  have last : gap (keep (p,w)) (k+d) = gap p.1 k := by
    change (ones (w.take (k+d)) : ℤ) - ones ((p.1.2++p.2).take (k+d)) = _
    rw [← he _ le_rfl (by simp)]
    simp only [shared,List.take_of_length_le (by simp [h₁,hv] : (p.1.1++p.2).length ≤ k+d),
      List.take_of_length_le (by simp [h₂,hv] : (p.1.2++p.2).length ≤ k+d),
      ones_append,gap,List.take_of_length_le h₁.le,List.take_of_length_le h₂.le]
    omega
  -- Trace a bad cut back to the old pair. For a late change in
  -- gap this requires *two* neighboring cut identities. For a large
  -- discrepancy it requires only the value at the offending cut.
  unfold gridEvent
  split
  next h =>
    obtain ⟨j,hj,hd,ha⟩ := h
    suffices ∃ i ≤ k, d ∣ k-i ∧ gridBad d u p.1 i by rw [ite_eq_left this]
    by_cases h : j ≤ k
    · have hdiv : d ∣ k-j := by
        rw [show k+d-j = k-j+d by omega] at hd
        exact (Nat.dvd_add_iff_left (dvd_refl _)).mpr hd
      refine ⟨j,h,hdiv,?_⟩
      have eq := old j h hdiv
      -- Equality of signed gaps is enough for either direction
      -- of the strict inequality in the definition of apart.
      rcases ha with ha|⟨hs,hu,ha⟩
      · left
        unfold gap at eq
        unfold apart at ha ⊢
        omega
      · -- The preceding boundary is also an old grid cut.
        have hi : d ∣ k-(j-d) := by
          rw [show k-(j-d) = k-j+d by omega]
          exact dvd_add hdiv (dvd_refl _)
        rw [old _ (by omega) hi,eq] at ha
        exact Or.inr ⟨hs,hu,ha⟩
    · -- There is no grid cut strictly inside the appended block.
      have hj' : j = k+d := by
        by_contra hn
        have := Nat.le_of_dvd (by omega : 0 < k+d-j) hd
        omega
      subst j
      refine ⟨k,le_rfl,by simp,Or.inl ?_⟩
      rcases ha with ha|⟨_,_,ha⟩
      · unfold gap at last
        unfold apart at ha ⊢
        omega
      · rw [Nat.add_sub_cancel, old k le_rfl (by simp),last] at ha
        contradiction
  next => split <;> norm_num

/-- The difference between two prefix counts of a single word lies
between zero and the distance between the cuts. -/
private theorem short_run (w : Word) {j i : ℕ} (hj : j ≤ i) (hi : i ≤ w.length) :
    ones (w.take j) ≤ ones (w.take i) ∧ ones (w.take i) ≤ ones (w.take j) + (i-j) := by
  have he := ones_append ((w.take i).take j) ((w.take i).drop j)
  rw [List.take_append_drop,List.take_take,min_eq_left hj] at he
  have hh := High.ones_le_length ((w.take i).drop j)
  rw [List.length_drop,List.length_take,min_eq_left hi] at hh
  omega

/-- One additional block of slack extends the estimate from cuts to
all times. The chosen next cut is j + the remainder of (k−j) modulo d. -/
theorem inside_cuts {d k u : ℕ} (hd : 0 < d) (hu : d ≤ u) (p : Pair)
    (hp : p ∈ space k ×ˢ space k) : event k u p ≤ cutEvent d k (u-d) p := by
  unfold event cutEvent
  split
  next h =>
    obtain ⟨j,hj,ha⟩ := h
    let i := j + (k-j)%d
    have hi : i ≤ k := by unfold i; have := Nat.mod_le (k-j) d; omega
    have he : j ≤ i := Nat.le_add_right _ _
    have hl : i-j < d := by unfold i; have := Nat.mod_lt (k-j) hd; omega
    have hh : d ∣ k-i := by
      unfold i
      rw [← Nat.sub_sub]
      exact Nat.dvd_sub_mod _
    -- Both changes lie in the same interval [0,i−j]. Their difference costs at
    -- most i−j, so one additional block suffices.
    have h₁ := short_run p.1 he (hi.trans (show p.1.length = k from hp.1).ge)
    have h₂ := short_run p.2 he (hi.trans (show p.2.length = k from hp.2).ge)
    have hb : apart p i (u-d) := by unfold apart at ha ⊢; omega
    rw [ite_eq_left (show ∃ i ≤ k, d ∣ k-i ∧ apart p i (u-d) from
      ⟨i,hi,hh,hb⟩)]
  next => split <;> norm_num

/-- The unconditioned construction also controls changes of the
gap on late blocks. Dropping that extra event lowers the probability. -/
theorem inside_block {d k u : ℕ} (hd : 0 < d) (hu : d ≤ u) (p : Pair)
    (hp : p ∈ space k ×ˢ space k) : event k u p ≤ gridEvent d k (u-d) p := by
  refine (inside_cuts hd hu p hp).trans ?_
  unfold cutEvent gridEvent
  split
  next h =>
    obtain ⟨j,hj,he,ha⟩ := h
    rw [ite_eq_left (show ∃ i ≤ k, d ∣ k-i ∧ gridBad d (u-d) p i from
      ⟨j,hj,he,Or.inl ha⟩)]
  next => split <;> norm_num

end Collatz.Profile
