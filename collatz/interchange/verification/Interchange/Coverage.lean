module

public import Interchange.History

/-! The two grids cover actual trials, including negative gaps at
later levels. In the first range we divide the coordinate interval
by the spacing of the inherited residue class. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

open Trial

def fits (R : ℕ) (b : ℤ) (t : Trial) :=
  |t.z| ≤ (2:ℤ)^(6*R)*factor b*factor (-t.k)

def stamp (first : Bool) (x : Word) (t : Trial) :=
  first = true → 0 ≤ t.k → ∃ j : ℤ, t.z = ↑(remHeight x t.k) + factor t.k*j

theorem actual_stamp {n : ℕ} {x : Word} {k : ℤ} (h : eligibleLift x k n) (y : ℕ) :
    stamp true x (state k (height n x.length) y) := by
  intro _ hk
  change 0 ≤ k at hk
  refine ⟨↑((height n x.length+1)/3^k.toNat : ℕ)-(↑y+1),?_⟩
  simp only [state,remHeight_eq h,factor,show (-k).toNat = 0 by omega,pow_zero,one_mul]
  have e := congrArg (fun z : ℕ => (z:ℤ)) (Nat.mod_add_div (height n x.length+1) (3^k.toNat))
  push_cast at e ⊢
  linarith

theorem rem_lt (x : Word) (k : ℤ) : (remHeight x k : ℤ) < factor k := by
  unfold remHeight factor
  split
  · exact_mod_cast Nat.mod_lt _ (by positivity : 0 < 3^k.toNat)
  · simp

theorem three_room (n : ℕ) : (3:ℤ)^n ≤ 2^(2*n) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by decide) (by decide) _

/-- The extra R in the radius allows rounding at either end of
the progression. The gap width is at most 3R or 130R. -/
theorem covered {R r m : ℕ} {f : Bool} {x : Word} {t : Trial}
    (size : 4800 ≤ R) (len : r ≤ 128*R) (room : 6*R+2*(2*R+r)+1 ≤ m)
    (low : lowerGap f R - r ≤ t.k) (high : t.k ≤ upperGap f R)
    (bd : fits R (upperGap f R) t) (cong : stamp f x t) :
    t ∈ grid f x (lowerGap f R - r) (width f R r) (2^m) := by
  apply grid_member.mpr
  refine ⟨low,?_,?_⟩
  · cases f <;> simp [width,lowerGap,upperGap] at high ⊢ <;> omega
  unfold fits factor at bd
  have two : (2:ℤ)^(6*R)*3^(2*R+r)*2 ≤ 2^m := by
    apply le_trans _ (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) room)
    rw [pow_succ,pow_add 2 (6*R)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (three_room _) (by positivity)) (by decide)
  have ps : 0 < (2:ℤ)^(6*R)*3^(2*R+r) := by positivity
  cases f with
  | false =>
    simp only [lowerGap,upperGap,Bool.false_eq_true,↓reduceIte] at bd low
    have le : (↑R:ℤ).toNat + (-t.k).toNat ≤ 2*R+r := by omega
    rw [mul_assoc,← pow_add] at bd
    have q := bd.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) le) (by positivity))
    have z := abs_le.mp q
    refine ⟨t.z,?_,?_,rfl⟩ <;> push_cast <;> omega
  | true =>
    simp only [lowerGap,upperGap,↓reduceIte] at bd low high
    have hi := span_lb size
    have pos : 0 ≤ t.k := by omega
    obtain ⟨j,eq⟩ := cong rfl pos
    have gap : (↑(3*span R):ℤ).toNat ≤ 2*R+r+t.k.toNat := by omega
    rw [show (-t.k).toNat = 0 by omega,pow_zero,mul_one] at bd
    have q := bd.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) gap) (by positivity))
    rw [pow_add 3,← mul_assoc,eq] at q
    have rem := rem_lt x t.k
    have pos3 : 0 < factor t.k := by unfold factor; positivity
    have range : |j| ≤ (2:ℤ)^(6*R)*3^(2*R+r)+1 := by
      apply le_of_mul_le_mul_left _ pos3
      rw [mul_add,mul_one]
      unfold factor at *
      rw [abs_le] at q
      rcases le_total 0 j with hj|hj
      · rw [abs_of_nonneg hj]; linarith
      · rw [abs_of_nonpos hj]; linarith
    have zj := abs_le.mp range
    refine ⟨j,?_,?_,?_⟩
    · push_cast; omega
    · push_cast; omega
    · simp [line,← eq]


/-- For nonzero gap, a bound on the gap alone suffices.
At zero gap we also need the bound on the discrepancy. -/
theorem awake {R : ℕ} {f : Bool} {t : Trial}
    (size : 4800 ≤ R) (lo : lowerGap f R-↑(3*span R) ≤ t.k)
    (hi : t.k ≤ upperGap f R) (nz : t.k ≠ 0 ∨ t.z ≠ 0)
    (bd : fits R (upperGap f R) t)
    (first : f = true → 0 < t.k) : ¬ t.quiet (R*8) := by
  intro quiet
  rcases ne_or_eq t.k 0 with ne|eq
  · have ge := order_gap (quiet.less (show R+4+3 ≤ R*8 by omega)) ne
    rw [pow_add] at ge
    have := span_pow size
    have a := span_lb size
    cases f <;> simp only [lowerGap,upperGap,Bool.false_eq_true,↓reduceIte] at lo hi <;> omega
  · have nonzero := nz.resolve_left (by exact not_not.mpr eq)
    have later : f = false := by cases f <;> first | rfl | exact False.elim ((first rfl).ne eq.symm)
    subst f
    have pos : 0 < t.z.natAbs := by omega
    have dv : 2^(R*8) ∣ t.z.natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr quiet.1
    have lower := Nat.le_of_dvd pos dv
    have lb : (2:ℤ)^(R*8) ≤ |t.z| := by rw [← Int.natCast_natAbs]; exact_mod_cast lower
    simp [fits,upperGap,factor,eq] at bd
    have small : (3:ℤ)^R < 2^(2*R) := by
      rw [pow_mul]
      exact pow_lt_pow_left₀ (by decide) (by decide) (by omega)
    have e := mul_lt_mul_of_pos_left small (show 0 < (2:ℤ)^(6*R) by positivity)
    rw [← pow_add,show 6*R+2*R = R*8 by omega] at e
    exact e.not_ge (lb.trans bd)

end Collatz.Interchange
