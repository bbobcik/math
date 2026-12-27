module

public import Interchange.OpeningMatch
public import Interchange.FirstRun

/-! Immediately after an opening match with positive gap, the
common zero makes the integer discrepancy negative. On the following
ones it stays negative, and the gap must exceed any fixed threshold.
Only finitely many starting gaps need a common run length. -/
@[expose] public section
namespace Collatz.Interchange

namespace Trial

theorem ones_grow (t : Trial) (r : ℕ) : t.k ≤ (t.advance (ones r)).k := by
  induction r generalizing t with
  | zero => exact le_rfl
  | succ r ih =>
    apply le_trans _ (ih (t.step true))
    simp only [step,↓reduceIte]
    split_ifs <;> simp only <;> omega

theorem ones_mono (t : Trial) {i j : ℕ} (h : i ≤ j) :
    (t.advance (ones i)).k ≤ (t.advance (ones j)).k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [ones_add,append]
  exact ones_grow _ _

theorem ones_neg {t : Trial} (neg : t.z < 0) (r : ℕ) :
    (t.advance (ones r)).z < 0 := by
  induction r generalizing t with
  | zero => exact neg
  | succ r ih =>
    apply ih (t := t.step true)
    have pos : 0 < factor t.k := by unfold factor; positivity
    simp only [step,↓reduceIte]
    split_ifs <;> simp only <;> omega

/-- If the gap has not changed in r original ones, the initial
integer discrepancy was divisible by 2^r. -/
theorem pause {t : Trial} {r : ℕ} (h : (t.advance (ones r)).k ≤ t.k) :
    (2:ℤ)^r ∣ t.z := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    have le := ones_grow (t.step true) r
    change ((t.step true).advance (ones r)).k ≤ t.k at h
    have same : t.same := by
      by_contra no
      have inc : (t.step true).k = t.k+1 := by simp [step,no]
      omega
    have eq : (t.step true).k = t.k := by simp [step,same]
    have z := ih (t := t.step true) (h.trans eq.ge)
    have twice := mul_dvd_mul_left (2:ℤ) z
    have e : 2*(t.step true).z = 3*t.z := by
      simp only [step,same,↓reduceIte]
      exact Int.mul_ediv_cancel_of_dvd (dvd_mul_of_dvd_right same _)
    rw [← pow_succ',e] at twice
    exact cancel_three twice

theorem eventually_up {t : Trial} (neg : t.z < 0) (D : ℕ) :
    ∃ r, t.k + ↑D ≤ (t.advance (ones r)).k := by
  induction D generalizing t with
  | zero => exact ⟨0,by simp [ones]⟩
  | succ D ih =>
    let r := t.z.natAbs
    have up : t.k < (t.advance (ones r)).k := by
      by_contra! h
      have dvd : 2^r ∣ t.z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr (pause h)
      have := Nat.le_of_dvd (by omega : 0 < t.z.natAbs) dvd
      exact (Nat.lt_two_pow_self (n := r)).not_ge this
    obtain ⟨s,hs⟩ := ih (ones_neg neg r)
    exact ⟨r+s,by rw [ones_add,append]; omega⟩

private theorem after_match (k : ℤ) (pos : 0 < k) : ((Trial.mk k 0).step false).z < 0 := by
  have large : (3:ℤ) ≤ factor k := by
    unfold factor
    exact le_self_pow₀ (by decide) (by omega)
  simp [step,same,delta,show factor (-k) = 1 by unfold factor; rw [show (-k).toNat = 0 by omega,pow_zero]]
  omega

theorem common_length (K : ℕ) :
    ∃ P ≥ 2, ∀ k : ℤ, 0 < k → k ≤ K →
      ↑K < ((Trial.mk k 0).advance (crest (P+1))).k := by
  suffices ∀ b : ℕ, ∃ P ≥ 2, ∀ k : ℤ, 0 < k → k ≤ b →
      ↑K < ((Trial.mk k 0).advance (crest (P+1))).k from this K
  intro b
  induction b with
  | zero => exact ⟨2,le_rfl,by intro k pos le; omega⟩
  | succ b ih =>
    obtain ⟨P,hP,prev⟩ := ih
    let k : ℤ := ↑(b+1:ℕ)
    let t := (Trial.mk k 0).step false
    have same : t.k = k := by simp [t,step,Trial.same]
    obtain ⟨r,hr⟩ := eventually_up (after_match k (by omega)) K
    refine ⟨P+r,by omega,?_⟩
    intro i pos hi
    change ↑K < (((Trial.mk i 0).step false).advance (ones (P+r+1))).k
    by_cases small : i ≤ b
    · exact lt_of_lt_of_le (prev i pos small)
        (ones_mono ((Trial.mk i 0).step false) (show P+1 ≤ P+r+1 by omega))
    have e : i = k := by omega
    subst i
    apply lt_of_lt_of_le _ (ones_mono t (show r ≤ P+r+1 by omega))
    change t.k+↑K ≤ (t.advance (ones r)).k at hr
    omega

end Trial
end Collatz.Interchange
