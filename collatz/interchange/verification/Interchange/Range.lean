module

public import Interchange.Charge

/-! Locating a scale for an arbitrary real interval. At the first
scale we allow lengths all the way up to the third block length.
This leaves the later upper gap at least as large as the initial
threshold. No power of three at that threshold is evaluated. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

def threshold := 3*level 1
def horizon := 3*level 3
def ceiling (j : ℕ) := if j=0 then threshold else level j

theorem level_le {i j : ℕ} (h : i ≤ j) : level i ≤ level j :=
  Nat.le_of_dvd (by have := level_large j; omega) (level_dvd h)

theorem level_range (L : ℕ) (h : horizon ≤ L) :
    ∃ j ≥ 2, 3*level (j+1) ≤ L ∧ L < 3*level (j+2) := by
  let P := fun i => L < 3*level (i+2)
  have ex : ∃ i, P i := ⟨L,by unfold P; have := level_size (L+2); omega⟩
  let j := Nat.find ex
  have large : L < 3*level (j+2) := Nat.find_spec ex
  have low : 2 ≤ j := by
    by_contra! hj
    have := level_le (show j+2 ≤ 3 by omega)
    unfold horizon at h
    omega
  have prev := Nat.find_min ex (show j-1 < j by omega)
  unfold P at prev
  rw [show j-1+2=j+1 by omega] at prev
  exact ⟨j,low,by omega,large⟩

theorem level_polynomial (j : ℕ) : level (j+2) ≤ level j ^ 36 := by
  apply (span_ub (level_large (j+1))).trans
  rw [show 36 = 6*6 by rfl,pow_mul]
  exact Nat.pow_le_pow_left (span_ub (level_large j)) _

theorem room_later {j L : ℕ} (h : L < 3*level (j+2)) :
    2^19200*(L+1) ≤ 2^(6*level j) := by
  have size := level_large j
  have room := scale_poly size (j := 36) (by decide)
  have le : L+1 ≤ 2^level j :=
    le_trans h ((Nat.mul_le_mul (by decide : 3 ≤ 2^64) (level_polynomial j)).trans room)
  apply (Nat.mul_le_mul_left _ le).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem room_initial : 2^19200*horizon ≤ 2^(6*level 0) := by decide +kernel

theorem ceiling_large {j : ℕ} (h : 2 ≤ j) : threshold ≤ level j := by
  have e := span_lb (level_large 1)
  apply le_trans _ (level_le h)
  exact (Nat.mul_le_mul_right _ (by decide : 3 ≤ 4800)).trans e

theorem choose_level {L : ℕ} (h : threshold ≤ L) :
    ∃ j, 3*level (j+1) ≤ L ∧ threshold ≤ ceiling j ∧
      2^19200*(L+1) ≤ 2^(6*level j) := by
  by_cases small : L < horizon
  · exact ⟨0,h,le_rfl,(Nat.mul_le_mul_left _ small).trans room_initial⟩
  obtain ⟨j,ge,lo,hi⟩ := level_range L (by omega)
  exact ⟨j,lo,by rw [ceiling,ite_eq_right (by omega)]; exact ceiling_large ge,room_later hi⟩

theorem screen_b (j : ℕ) : (screen j).b = ↑(ceiling j) := by
  by_cases hj : j=0
  · subst j; rfl
  · simp [screen,ceiling,screens,upperGap,hj]

theorem screen_a {j : ℕ} (h : 0 < j) : (screen j).a = -(level j:ℤ) := by
  simp [screen,screens,lowerGap,h.ne']

/-- The selected word begins at cut i. Its relative multipliers
are uniformly bounded in both directions. -/
structure Segment (n i L : ℕ) : Prop where
  band : ∀ l ≤ L, bounded 9600 (InverseTree.forwardBits l (height n i))
  tests : ∀ j, respects j [] (InverseTree.forwardBits L (height n i))

theorem History.segment {V : ℕ → Bool} (h : History V) {n i L : ℕ}
    (a : realizes (height n i) (recordOf V L)) : Segment n i L := by
  have e := a.2
  rw [record_length] at e
  refine ⟨fun l le => ?_,fun j => by rw [e]; exact h.tests j L⟩
  obtain ⟨v,hv⟩ := record_extension V le
  rw [hv] at a
  have eq := (split_word.mp a).1.2
  rw [record_length] at eq
  rw [eq]
  exact h.band l

theorem Segment.gains {n i L : ℕ} (s : Segment n i L) {l : ℕ} (lo : i ≤ l) (hi : l ≤ i+L) :
    gain n i ≤ gain n l * 2^9600 ∧ gain n l ≤ gain n i * 2^9600 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le lo
  have b := s.band r (by omega)
  unfold bounded slope at b
  rw [InverseTree.forwardBits_length] at b
  change 1 ≤ gain (height n i) r * 2^9600 ∧ gain (height n i) r ≤ 2^9600 at b
  rw [gain_add,mul_assoc]
  exact ⟨le_mul_of_one_le_right (gain_pos _ _).le b.1,
    mul_le_mul_of_nonneg_left b.2 (gain_pos _ _).le⟩

theorem Segment.ratio {n i L : ℕ} (s : Segment n i L)
    {r t : ℕ} (lr : i ≤ r) (hr : r ≤ i+L) (lt : i ≤ t) (ht : t ≤ i+L) :
    gain n r ≤ 2^19200 * gain n t := by
  have e := (s.gains lr hr).2
  have f := (s.gains lt ht).1
  apply e.trans
  rw [show 19200 = 9600+9600 by rfl,pow_add,mul_comm _ (gain n t),← mul_assoc]
  exact mul_le_mul_of_nonneg_right f (by positivity)

end Collatz.Interchange
