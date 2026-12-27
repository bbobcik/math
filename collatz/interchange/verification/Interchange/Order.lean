module

public import Interchange.Trial

/-! Initial agreement of the two bit records. Divisibility by powers
of two handles zero without a special value for infinite order.
A single choice of first bit can force a difference at the earliest
possible tick, independently of all intervening choices. -/
@[expose] public section
namespace Collatz.Interchange.Trial

def quiet (t : Trial) (n : ℕ) := (2:ℤ)^n ∣ t.z ∧ (2:ℤ)^n ∣ delta t.k
def due (t : Trial) (n : ℕ) := t.quiet n ∧ (2:ℤ)^(n+1) ∣ delta t.k ∧ ¬ (2:ℤ)^(n+1) ∣ t.z

theorem quiet.zero (t : Trial) : t.quiet 0 := by simp [quiet]

theorem quiet.less {t : Trial} {n m : ℕ} (a : t.quiet n) (le : m ≤ n) : t.quiet m :=
  ⟨dvd_trans (pow_dvd_pow _ le) a.1,dvd_trans (pow_dvd_pow _ le) a.2⟩

theorem quiet.parities {t : Trial} {n : ℕ} (h : t.quiet (n+1)) :
    t.same ∧ 2 ∣ delta t.k := by
  simpa only [quiet,same,pow_one] using h.less (show 1 ≤ n+1 by omega)

theorem quiet.rule {t : Trial} {n : ℕ} (h : t.quiet (n+1)) (a : Bool) :
    (t.step a).k = t.k ∧ 2*(t.step a).z = if a then 3*t.z else t.z+delta t.k := by
  obtain ⟨e,f⟩ := h.parities
  rw [step,ite_eq_left e]
  refine ⟨rfl,Int.mul_ediv_cancel_of_dvd ?_⟩
  cases a
  · exact Int.dvd_add e f
  · exact dvd_mul_of_dvd_right e _

theorem quiet.next {t : Trial} {n : ℕ} (h : t.quiet (n+1)) (a : Bool) :
    (t.step a).quiet n := by
  obtain ⟨e,f⟩ := h.rule a
  refine ⟨?_,by rw [e]; exact (h.less (Nat.le_succ n)).2⟩
  apply (mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp
  rw [f,← pow_succ']
  cases a
  · exact Int.dvd_add h.1 h.2
  · exact dvd_mul_of_dvd_right h.1 _

theorem quiet.still {t : Trial} {w : Word} (h : t.quiet w.length) :
    (t.advance w).k = t.k := by
  induction w generalizing t with
  | nil => rfl
  | cons a w ih => exact (ih (h.next a)).trans (h.rule a).1

theorem cancel_three {z : ℤ} {n : ℕ} (h : (2:ℤ)^n ∣ 3*z) :
    (2:ℤ)^n ∣ z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at h ⊢
    have e : 2 ∣ 3*z := dvd_trans (dvd_mul_right ..) h
    obtain ⟨x,rfl⟩ : 2 ∣ z := by omega
    rw [mul_left_comm] at h
    exact mul_dvd_mul_left _ (ih ((mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp h))

theorem due.next {t : Trial} {n : ℕ} (h : t.due (n+1)) (a : Bool) :
    (t.step a).due n := by
  refine ⟨h.1.next a,by rw [(h.1.rule a).1]; exact h.1.2,?_⟩
  intro bad
  have f := mul_dvd_mul_left (2:ℤ) bad
  rw [← pow_succ',(h.1.rule a).2] at f
  cases a
  · exact h.2.2 (by
      have l : (2:ℤ)^(n+1+1) ∣ t.z + delta t.k := f
      simpa using Int.dvd_sub l h.2.1)
  · exact h.2.2 (cancel_three f)


theorem quiet.choose {t : Trial} {n : ℕ} (h : t.quiet (n+1)) (e : ¬ t.quiet (n+2)) :
    ∃ a : Bool, (t.step a).due n := by
  have good (a : Bool) : (t.step a).quiet n ∧ (2:ℤ)^(n+1) ∣ delta (t.step a).k :=
    ⟨h.next a,by rw [(h.rule a).1]; exact h.2⟩
  by_cases z : (2:ℤ)^(n+1) ∣ (t.step true).z
  · have f := mul_dvd_mul_left (2:ℤ) z
    rw [← pow_succ',(h.rule true).2] at f
    have old : (2:ℤ)^(n+2) ∣ t.z := cancel_three f
    refine ⟨false,(good false).1,(good false).2,fun b => e ⟨old,?_⟩⟩
    have l := mul_dvd_mul_left (2:ℤ) b
    rw [← pow_succ',(h.rule false).2] at l
    have dv : (2:ℤ)^(n+2) ∣ t.z + delta t.k := l
    simpa using Int.dvd_sub dv old
  · exact ⟨true,(good true).1,(good true).2,z⟩

theorem due.after {t : Trial} {n : ℕ} (w : Word) (h : t.due (w.length+n)) :
    (t.advance w).due n := by
  induction w generalizing t with
  | nil => simpa using h
  | cons a w ih =>
    rw [List.length_cons,Nat.succ_add] at h
    exact ih (h.next a)

theorem due.not_quiet {t : Trial} {n m : ℕ} (h : t.due n) (lt : n < m) :
    ¬ t.quiet m := fun e => h.2.2 (e.less lt).1

theorem boundary {t : Trial} {m : ℕ} (e : ¬ t.quiet m) :
    ∃ n < m, t.quiet n ∧ ¬ t.quiet (n+1) := by
  induction m with
  | zero => exact False.elim (e (quiet.zero t))
  | succ m ih =>
    by_cases h : t.quiet m
    · exact ⟨m,by omega,h,e⟩
    obtain ⟨n,l,g,b⟩ := ih h
    exact ⟨n,by omega,g,b⟩

theorem first_flip {t : Trial} (h : ¬ t.quiet 1) : ¬ t.same := by
  intro same
  apply h
  have := factor_odd t.k
  have := factor_odd (-t.k)
  rw [quiet,pow_one]
  exact ⟨same,by unfold delta; omega⟩


private theorem even_power (r : ℕ) : ∃ a : ℤ, (3:ℤ)^(2*r) = 8*a+1 := by
  induction r with
  | zero => exact ⟨0,rfl⟩
  | succ r ih =>
    obtain ⟨a,e⟩ := ih
    rw [Nat.mul_succ,pow_add,e]
    exact ⟨9*a+1,by ring⟩

private theorem odd_cancel {x a : ℤ} {n : ℕ} (h : (2:ℤ)^n ∣ (2*a+1)*x) :
    (2:ℤ)^n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at h ⊢
    have e : 2 ∣ (2*a+1)*x := dvd_trans (dvd_mul_right ..) h
    rw [add_mul,mul_assoc,one_mul] at e
    obtain ⟨y,rfl⟩ : 2 ∣ x := by omega
    rw [mul_left_comm] at h
    exact mul_dvd_mul_left _ (ih ((mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp h))

/-- The order of 9 modulo 2^(n+3) is at least 2^n. -/
private theorem nine {d n : ℕ} (pos : 0 < d)
    (h : (2:ℤ)^(n+3) ∣ 3^(2*d)-1) : 2^n ≤ d := by
  induction n generalizing d with
  | zero => exact pos
  | succ n ih =>
    have hd : 2 ∣ d := by
      have div : (16:ℤ) ∣ 3^(2*d)-1 :=
        dvd_trans (pow_dvd_pow (2:ℤ) (show 4 ≤ n+1+3 by omega)) h
      by_contra nod
      have eq : d = d/2+d/2+1 := by omega
      obtain ⟨s,es⟩ := even_power (d/2)
      conv at div =>
        rhs
        lhs
        rhs
        rhs
        rw [eq]
      rw [Nat.mul_succ,Nat.mul_add,pow_add,pow_add,es] at div
      have id : (8*s+1)*(8*s+1)*3^2-1 = 16*(36*s*s+9*s)+8 := by ring
      rw [id] at div
      omega
    obtain ⟨v,rfl⟩ := hd
    obtain ⟨w,ew⟩ := even_power v
    have fact : (3:ℤ)^(2*(2*v))-1 = 2*((2*(2*w)+1)*(3^(2*v)-1)) := by
      rw [show 2*(2*v) = 2*v+2*v by omega,pow_add,ew]
      ring
    rw [fact,show n+1+3 = n+3+1 by omega,pow_succ'] at h
    have dd := (mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp h
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (ih (by omega) (odd_cancel dd))

theorem order_gap {t : Trial} {n : ℕ} (h : t.quiet (n+3)) (ne : t.k ≠ 0) :
    2^n ≤ t.k.natAbs := by
  have cmp : (2:ℤ)^(n+3) ∣ 3^t.k.natAbs-1 := by
    have e := h.2
    unfold delta factor at e
    by_cases hz : 0 < t.k
    · rw [show (-t.k).toNat = 0 by omega,pow_zero,show t.k.toNat = t.k.natAbs by omega] at e
      exact (by simpa using Int.dvd_neg.mpr e)
    · rw [show t.k.toNat = 0 by omega,pow_zero,show (-t.k).toNat = t.k.natAbs by omega] at e
      exact e
  have he : 2 ∣ t.k.natAbs := by
    have dv : (8:ℤ) ∣ 3^t.k.natAbs-1 :=
      dvd_trans (pow_dvd_pow (2:ℤ) (show 3 ≤ n+3 by omega)) cmp
    by_contra nod
    have eq : t.k.natAbs = 2*(t.k.natAbs/2)+1 := by omega
    obtain ⟨s,es⟩ := even_power (t.k.natAbs/2)
    rw [eq,pow_succ,es] at dv
    omega
  obtain ⟨d,hd⟩ := he
  rw [hd] at cmp ⊢
  exact (nine (by omega) cmp).trans (by omega)

end Collatz.Interchange.Trial
