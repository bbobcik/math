module

public import Interchange.BaseLaw

/-! Block tests for trials with a prescribed upper gap. Survival
requires a possible parity difference within the next group at each
cut. A failed trial contributes zero from then on. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

open Classical

def survives (b : ℤ) (g : ℕ) (t : Trial) (w : Word) :=
  ∀ u v : Word, w = u ++ v → (t.advance u).k ≤ b ∧ ¬ (t.advance u).quiet g

def remaining (b : ℤ) (g : ℕ) (t : Trial) (w : Word) :=
  if survives b g t w then cost t w else 0

theorem survives.start {b : ℤ} {g : ℕ} {t : Trial} {w : Word} (h : survives b g t w) :
    ¬ t.quiet g := (h [] w rfl).2

theorem survives.split {b : ℤ} {g : ℕ} {t : Trial} {u v : Word}
    (h : survives b g t (u++v)) :
    survives b g t u ∧ survives b g (t.advance u) v := by
  constructor
  · rintro w y rfl
    exact h w (y++v) (List.append_assoc ..)
  · rintro w y rfl
    rw [← Trial.append]
    exact h (u++w) y (List.append_assoc ..).symm

theorem stake_anti {i j : ℤ} (le : i ≤ j) : stake j ≤ stake i := by
  have e : j = i + ↑(j-i).toNat := by omega
  unfold stake
  conv => lhs; rhs; rw [e]
  rw [zpow_add₀ (by norm_num),zpow_natCast]
  exact mul_le_of_le_one_right (stake_pos _).le (pow_le_one₀ (by norm_num) (by norm_num))

namespace Law

variable {R : ℕ} {p d : ℝ} {next : Word → Law}

/-- A group of eight old blocks pays one discount. Split off such
groups successively, retaining mass only on surviving histories. -/
theorem killed (h : ∀ x, Contracts (next x) R p d) (size : 0 < R)
    (hd : 0 ≤ d) (hp : p ≤ 1) (le : p*d ≤ 1)
    (x : Word) (n : ℕ) (t : Trial) (b : ℤ) :
    (chain next x (8*n)).avg (remaining b (R*8) t) ≤ (1-p*d)^n*stake t.k := by
  have pos := sub_nonneg.mpr le
  induction n generalizing x t with
  | zero =>
    rw [pow_zero,one_mul]
    change remaining b (R*8) t [] ≤ _
    unfold remaining
    split
    · exact le_rfl
    · exact (stake_pos _).le
  | succ n ih =>
    rw [Nat.mul_succ,add_comm,chain_add]
    by_cases q : t.quiet (R*8)
    · apply upper
      intro w _
      apply upper
      intro v _
      rw [remaining,ite_eq_right (fun hs => hs.start q)]
      exact mul_nonneg (pow_nonneg pos _) (stake_pos _).le
    have drop := (group h size hd hp x 8 (by decide)).drop t q
    rw [pow_succ,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left drop (pow_nonneg pos n))
    rw [← Law.mul]
    apply mono
    intro w _
    apply le_trans _ (ih (x++w) (t.advance w))
    apply mono
    intro v _
    unfold remaining
    by_cases ok : survives b (R*8) t (w++v)
    · rw [ite_eq_left ok,ite_eq_left ok.split.2,cost,Trial.append]; exact le_rfl
    rw [ite_eq_right ok]
    split <;> first | exact (stake_pos _).le | exact le_rfl

theorem survival_prob (h : ∀ x, Contracts (next x) R p d) (size : 0 < R)
    (hd : 0 ≤ d) (hp : p ≤ 1) (le : p*d ≤ 1)
    (x : Word) (n : ℕ) (t : Trial) (b : ℤ) :
    stake b * (chain next x (8*n)).prob (survives b (R*8) t) ≤ (1-p*d)^n*stake t.k := by
  refine le_trans (markov _ _ (remaining b (R*8) t) ?_ ?_) (killed h size hd hp le x n t b)
  · intro w _
    unfold remaining
    split <;> first | exact (stake_pos _).le | exact le_rfl
  · intro w _ hw
    rw [remaining,ite_eq_left hw]
    exact stake_anti (hw w [] (List.append_nil _).symm).1

theorem low_prob (h : ∀ x, Contracts (next x) R p d) (hd : 0 ≤ d)
    (x : Word) (n : ℕ) (t : Trial) (a : ℤ) :
    stake a * (chain next x n).prob (fun w => (t.advance w).k < a) ≤ stake t.k :=
  (markov _ _ (cost t) (fun _ _ => (stake_pos _).le)
    (fun _ _ lt => stake_anti lt.le)).trans (chain_weak h hd x n t)


theorem atom (h : ∀ x, Contracts (next x) R p d)
    (hp : p ≤ 1) (x : Word) (n : ℕ) (w : Word) :
    (chain next x n).prob (fun v => v = w) ≤ (1-p)^n := by
  induction n generalizing x w with
  | zero => rw [pow_zero]; exact (range ..).2
  | succ n ih =>
    let a := w.headD true
    let bad := fun u => ¬ begins (!a) u
    have mass : (next x).prob bad ≤ 1-p := by
      have l := (next x).complement (begins (!a))
      unfold bad
      linarith [(h x).first (!a)]
    rw [pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_left mass (pow_nonneg (sub_nonneg.mpr hp) n))
    unfold prob
    rw [← Law.mul]
    apply (next x).mono
    intro u hu
    have l := (h x).len u hu
    by_cases ok : bad u
    · rw [indicator_yes ok,mul_one]
      apply le_trans _ (ih (x++u) (w.drop R))
      apply mono
      intro v _
      dsimp only
      by_cases eq : u++v=w
      · rw [← eq,← l,List.drop_left]; simp
      · rw [indicator_no eq]; exact indicator_pos _
    · rw [indicator_no ok,mul_zero]
      apply upper
      intro v _
      have ne : u++v ≠ w := by
        intro e
        have b : begins (!a) u := by unfold bad at ok; exact not_not.mp ok
        obtain ⟨z,rfl⟩ := b
        have ha : w.headD true = !a := by rw [← e]; rfl
        exact (Bool.not_eq_self a).mp ha.symm
      dsimp only
      rw [indicator_no ne]

end Law
end Collatz.Interchange
