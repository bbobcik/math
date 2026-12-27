module

public import Interchange.Range

/-! Apply the symbolic tests to the two actual paths. We need the
entry divisibility only at level zero. Above it the test works for
any state in the indicated gap and size ranges. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

open Trial InverseTree
namespace Pair

variable (p : Pair)

/-- Cover an interval starting anywhere inside the segment,
including the case of simultaneous starts. -/
theorem escape {i L j u l : ℕ} (s : Segment p.n i L)
    (origin : 0 < p.n) (a : p.present u) (lo : i ≤ u) (hi : u+l ≤ i+L)
    (len : 3*level (j+1) ≤ l)
    (entry : j=0 → 3^threshold ∣ height p.n i+1)
    (low : (screen j).a ≤ p.k u)
    (trial : ∀ r, u ≤ r → r < u+l →
      p.k r ≤ ceiling j ∧ ¬ p.joint r ∧ |p.error r| ≤ 2^(6*level j)*(3:ℝ)^ceiling j) :
    False := by
  let w := forwardBits L (height p.n i)
  have wl : w.length = L := forwardBits_length ..
  have h : realizes (height p.n i) w := ⟨height_pos origin _,by rw [wl]⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le lo
  change 3*span (level j) ≤ l at len
  apply crossing (s.tests j) (p.tracks_on a h) _ low
  · intro x z eq left right
    let r := i+x.length
    obtain ⟨cost,no,bd⟩ := trial r (by unfold r; omega) (by unfold r; omega)
    dsimp only
    rw [screen_b]
    refine ⟨cost,?_,p.error_fit bd,?_⟩
    · by_contra! e
      exact no ((p.joint_iff _).mpr e)
    · by_cases first : j=0
      · subst j
        have hx := (split_word.mp (show realizes (height p.n i) (x++z) by rw [← eq]; exact h)).1
        have fine : eligibleLift x (p.k r) (height p.n i) := by
          refine ⟨hx,dvd_trans (pow_dvd_pow _ ?_) (entry rfl)⟩
          change p.k r ≤ ↑threshold at cost
          omega
        have st := actual_stamp fine (height p.x (p.clock r))
        rw [← height_add] at st
        exact st
      · exact fun impossible => False.elim (first (of_decide_eq_true impossible))
  · rw [forwardBits_length]
    omega

/-- A terminal discrepancy of at most one also covers the
comparison just before a final run of odd inputs. -/
theorem approach {i L j u l : ℕ} (s : Segment p.n i L) (origin : 0 < p.n)
    (a : p.present u) (lo : i ≤ u) (hi : u+l ≤ i+L) (len : 3*level (j+1) ≤ l)
    (room : 2^19200*(l+1) ≤ 2^(6*level j))
    (entry : j=0 → 3^threshold ∣ height p.n i+1)
    (low : (screen j).a ≤ p.k u)
    (trial : ∀ r, u ≤ r → r < u+l → p.k r ≤ ceiling j ∧ ¬ p.joint r)
    (endpt : |p.error (u+l)| ≤ 1) : False := by
  apply p.escape s origin a lo hi len entry low
  intro r lr hr
  obtain ⟨le,no⟩ := trial r lr hr
  refine ⟨le,no,?_⟩
  have one : (1:ℝ) ≤ 3^ceiling j := one_le_pow₀ (by norm_num)
  apply (p.error_bound (p.later a lr) hr.le (C := 2^19200) (by positivity) one
    (fun t l h => s.ratio (by omega) (by omega) (by omega) (by omega))
    (fun t low high => by
      have c := power_mono (trial t (by omega) high).1
      simpa only [power,zpow_natCast] using c) (endpt.trans one)).trans
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have bound : 2^19200*((u+l-r)+1) ≤ 2^(6*level j) :=
    (Nat.mul_le_mul_left _ (by omega : u+l-r+1 ≤ l+1)).trans room
  exact_mod_cast bound


theorem error_joint {i : ℕ} (a : p.joint i) : p.error i = 0 := by
  obtain ⟨eq,hit⟩ := a
  simp [error,eq,power,val,hit]

/-- Shorten the tested interval at the first coincidence of both
coordinates. No first-contact hypothesis on the incoming path is used. -/
theorem first_stop {u v : ℕ} (le : u ≤ v) (gap : p.k v ≤ 0) (endpt : |p.error v| ≤ 1) :
    ∃ l, u+l ≤ v ∧ p.k (u+l) ≤ 0 ∧ |p.error (u+l)| ≤ 1 ∧
      ∀ r, u ≤ r → r < u+l → ¬ p.joint r := by
  classical
  have ex : ∃ t, u ≤ t ∧ (t=v ∨ p.joint t) := ⟨v,le,Or.inl rfl⟩
  let t := Nat.find ex
  have minimal {r} (lo : u ≤ r) (either : r=v ∨ p.joint r) : t ≤ r :=
    Nat.find_min' ex ⟨lo,either⟩
  have tv := minimal le (Or.inl rfl)
  obtain ⟨lo,stop⟩ := Nat.find_spec ex
  change u ≤ t at lo
  change t=v ∨ p.joint t at stop
  refine ⟨t-u,?_⟩
  rw [Nat.add_sub_of_le lo]
  refine ⟨tv,?_,?_,fun r h lt eq => lt.not_ge (minimal h (Or.inr eq))⟩
  · rcases stop with h|a
    · exact h ▸ gap
    · exact a.1.le
  · rcases stop with h|a
    · exact h ▸ endpt
    · rw [p.error_joint a,abs_zero]; norm_num

theorem threshold_pos : 0 < threshold := by unfold threshold; have := level_large 1; omega

/-- At the last occurrence of a large gap the visitor is present
and the gap equals the threshold exactly. It must spend at least
that many ticks to return to a nonpositive gap. -/
theorem gap_limit {i L u : ℕ} (s : Segment p.n i L) (origin : 0 < p.n)
    (a : p.present u) (lo : i ≤ u) (hi : u ≤ i+L)
    (entry : 3^threshold ∣ height p.n i+1)
    (gap : p.k (i+L) ≤ 0) (endpt : |p.error (i+L)| ≤ 1) : p.k u < threshold := by
  by_contra! h
  let P := fun t => (threshold:ℤ) ≤ p.k t
  let t := Nat.findGreatest P (i+L)
  have last : ∀ r ≤ i+L, P r → r ≤ t := fun _ h e => Nat.le_findGreatest h e
  have tu := last u hi h
  have top : (threshold:ℤ) ≤ p.k t := Nat.findGreatest_spec hi (show P u from h)
  have tl : t ≤ i+L := Nat.findGreatest_le _
  have pos := threshold_pos
  have lt : t < i+L := lt_of_le_of_ne tl (by intro eq; rw [eq] at top; omega)
  have atT := p.later a tu
  have after (r) (low : t < r) (high : r ≤ i+L) : p.k r < threshold :=
    lt_of_not_ge (fun e => low.not_ge (last _ high e))
  have eq : p.k t = threshold := by
    have := after (t+1) (by omega) lt
    have := p.drift atT (show t ≤ t+1 by omega)
    omega
  obtain ⟨l,len,nonpos,small,no⟩ := p.first_stop tl gap endpt
  have dur : threshold ≤ l := by
    have := p.drift atT (Nat.le_add_right t l)
    omega
  obtain ⟨j,long,high,room⟩ := choose_level dur
  apply p.approach s origin atT (lo.trans tu) len long room (fun _ => entry) _ _ small
  swap
  · intro r hr hr'
    exact ⟨by
      rcases hr.eq_or_lt with rfl|b
      · omega
      · have := after r b (by omega)
        omega,no _ hr hr'⟩
  · by_cases j0 : j = 0
    · subst j
      exact eq.ge
    rw [screen_a (by omega)]
    omega

/-- At a bounded gap the last approach is short. This bounds the
difference at the cut, even if equality was reached much earlier
than the final time. -/
theorem near_end {i L u : ℕ} (s : Segment p.n i L) (origin : 0 < p.n)
    (a : p.present u) (lo : i ≤ u) (hi : u ≤ i+L)
    (entry : 3^threshold ∣ height p.n i+1)
    (gap : p.k (i+L) ≤ 0) (endpt : |p.error (i+L)| ≤ 1)
    (low : -(threshold:ℤ) ≤ p.k u) :
    |p.error u| ≤ 2^19200*(3:ℝ)^threshold*(horizon+1:ℝ) := by
  obtain ⟨l,len,_,small,no⟩ := p.first_stop hi gap endpt
  have cap (r : ℕ) (h : u ≤ r) (b : r < u+l) : p.k r < threshold :=
    p.gap_limit s origin (p.later a h) (lo.trans h) (by omega) entry gap endpt
  have short : l < horizon := by
    by_contra! long
    obtain ⟨j,j2,l₁,l₂⟩ := level_range _ long
    have le := ceiling_large j2
    exact p.approach s origin a lo len l₁ (room_later l₂) (fun _ => entry)
      (by rw [screen_a (by omega)]; omega)
      (fun r h b => ⟨by rw [ceiling,ite_eq_right (by omega)]; have := cap r h b; omega,
        no _ h b⟩) small
  have one : (1:ℝ) ≤ 3^threshold := one_le_pow₀ (by norm_num)
  apply (p.error_bound a (Nat.le_add_right u l) (C := 2^19200) (by positivity) one
    (fun r hr hr' => s.ratio lo hi (by omega) (by omega))
    (fun r hr hr' => by simpa only [power,zpow_natCast] using power_mono (cap r hr hr').le)
    (small.trans one)).trans
  rw [Nat.add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right short.le 1)
    (by positivity)

end Pair
end Collatz.Interchange
