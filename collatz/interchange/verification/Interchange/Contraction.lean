module

public import Interchange.Law

/-! A loss of expected weight at a parity difference, with uniform
control under composition and conditioning. All bounds are conditional
on the entire word chosen before the next block. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

def stake (k : ℤ) := (7/10:ℝ)^k
theorem stake_pos (k : ℤ) : 0 < stake k := by exact zpow_pos (by norm_num : (0:ℝ) < 7/10) _
def cost (t : Trial) (w : Word) := stake (t.advance w).k
def begins (a : Bool) (w : Word) := ∃ v, w = a::v

theorem begins_append {a : Bool} {u : Word} (h : 0 < u.length) (v : Word) :
    begins a (u ++ v) ↔ begins a u := by
  cases u with
  | nil => simp at h
  | cons b u => simp [begins]

/-- At every past either initial bit retains mass at least p.
The improvement d applies when a parity difference can occur within
the block. -/
structure Contracts (D : Law) (R : ℕ) (p d : ℝ) : Prop where
  len : ∀ w, D.ok w → w.length = R
  first : ∀ a, p ≤ D.prob (begins a)
  drop : ∀ t : Trial, ¬ t.quiet R → D.avg (cost t) ≤ (1-d)*stake t.k

namespace Contracts
variable {D : Law} {R : ℕ} {p d : ℝ}

theorem weak (h : Contracts D R p d) (hd : 0 ≤ d) (t : Trial) :
    D.avg (cost t) ≤ stake t.k := by
  by_cases q : t.quiet R
  · exact D.upper fun w hw => by
      unfold cost
      rw [Trial.quiet.still (show t.quiet w.length by rw [h.len _ hw]; exact q)]
  · exact (h.drop t q).trans (mul_le_of_le_one_left (stake_pos _).le (by linarith))

theorem condition {P : Word → Prop} (h : Contracts D R p d)
    {r : ℝ} (hr : 0 ≤ r)
    (loss : D.prob (fun w => ¬ P w) ≤ r)
    {e : ℝ} (he : 0 ≤ e) (le : r+e ≤ d) (pos : 0 < D.prob P) :
    Contracts (D.keep P pos) R (p-r) e := by
  refine ⟨fun w hw => h.len w hw.1,fun a => ?_,fun t hot => ?_⟩
  · linarith [D.keep_prob pos (begins a),h.first a]
  · have s := stake_pos t.k
    apply (D.keep_bound pos (cost t) fun _ _ => (stake_pos _).le).trans
    rw [div_le_iff₀ pos]
    apply (h.drop t hot).trans
    by_cases small : e ≤ 1
    · have cmp : 1-d ≤ (1-e)*D.prob P := by
        have a := D.complement P
        nlinarith only [le,loss,hr,he,small,a]
      rw [mul_right_comm _ (stake _)]
      exact mul_le_mul_of_nonneg_right cmp s.le
    · have nonneg := D.lower (f := cost t) (a := 0) fun _ _ => (stake_pos _).le
      have := nonneg.trans (h.drop t hot)
      nlinarith

theorem decrease (h : Contracts D R p d) {p' d' : ℝ} (lp : p' ≤ p) (ld : d' ≤ d) :
    Contracts D R p' d' :=
  ⟨h.len,fun a => lp.trans (h.first a),fun t hot => (h.drop t hot).trans
    (mul_le_mul_of_nonneg_right (by linarith) (stake_pos _).le)⟩

end Contracts

namespace Law
variable {R : ℕ} {p d : ℝ} {next : Word → Law}

theorem chain_length (h : ∀ x, Contracts (next x) R p d)
    (x : Word) (n : ℕ) (w : Word) (hw : (chain next x n).ok w) : w.length = R*n := by
  induction n generalizing x w with
  | zero => change w = [] at hw; simp [hw]
  | succ n ih =>
    obtain ⟨u,v,hu,hv,rfl⟩ := hw
    rw [List.length_append,(h x).len u hu,ih _ _ hv,Nat.mul_succ,add_comm]

theorem chain_weak (h : ∀ x, Contracts (next x) R p d) (hd : 0 ≤ d)
    (x : Word) (n : ℕ) (t : Trial) : (chain next x n).avg (cost t) ≤ stake t.k := by
  induction n generalizing x t with
  | zero => exact le_rfl
  | succ n ih =>
    apply le_trans _ ((h x).weak hd t)
    apply (next x).mono
    intro w _
    simp only [cost,Trial.append]
    exact ih _ _

/-- If a flip has been forced by a previous bit, the block
containing its due date gives the entire one-block saving. -/
theorem chain_due (h : ∀ x, Contracts (next x) R p d) (hd : 0 ≤ d)
    (x : Word) {n : ℕ} {t : Trial} {i : ℕ}
    (due : t.due i) (hi : i < R*n) :
    (chain next x n).avg (cost t) ≤ (1-d)*stake t.k := by
  induction n generalizing x t i with
  | zero => simp at hi
  | succ n ih =>
    by_cases now : i < R
    · apply le_trans _ ((h x).drop t (due.not_quiet now))
      apply (next x).mono
      intro w _
      simp only [cost,Trial.append]
      exact chain_weak h hd _ _ _
    · apply (next x).upper
      intro w hw
      have len := (h x).len _ hw
      have st := (due.1.less (show w.length ≤ i by omega)).still
      have due' := Trial.due.after (n := i-R) w
        (show t.due (w.length+(i-R)) by rw [show w.length+(i-R)=i by omega]; exact due)
      rw [Nat.mul_succ] at hi
      simp only [cost,Trial.append]
      rw [← st]
      exact ih _ due' (by omega)


theorem chain_first (h : ∀ x, Contracts (next x) R p d) (size : 0 < R)
    (x : Word) (n : ℕ) (a : Bool) :
    (chain next x (n+1)).prob (begins a) = (next x).prob (begins a) := by
  apply (next x).agree
  intro u hu
  have pos := (h x).len u hu
  change (chain next (x++u) n).avg (fun v => indicator (begins a (u++v))) = _
  simp only [begins_append (show 0 < u.length by omega),Law.const]

/-- At the first bit of the group, one choice arranges a flip at
the earliest possible tick. Only the mass of that one bit is
charged, even when many whole blocks intervene. -/
theorem group (h : ∀ x, Contracts (next x) R p d) (size : 0 < R)
    (hd : 0 ≤ d) (hp : p ≤ 1) (x : Word) (n : ℕ) (pos : 0 < n) :
    Contracts (chain next x n) (R*n) p (p*d) := by
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨chain_length h x _,fun a => by rw [chain_first h size]; exact (h x).first a,?_⟩
    intro t hot
    obtain ⟨i,hi,q,nq⟩ := Trial.boundary hot
    by_cases now : i < R
    · have cmp : p*d ≤ d := mul_le_of_le_one_left hd hp
      apply le_trans _ ((h x).decrease le_rfl cmp |>.drop t (fun e => nq (e.less now)))
      apply (next x).mono
      intro w _
      simp only [cost,Trial.append]
      exact chain_weak h hd _ _ _
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨a,choice⟩ := q.choose nq
      let F := fun w => (chain next (x++w) n).avg (fun v => cost t (w++v))
      let C := d*stake t.k
      have per : ∀ w, (next x).ok w → F w + C*indicator (begins a w) ≤ stake t.k := by
        intro w hw
        have len := (h x).len w hw
        have st := (q.less (show w.length ≤ i+1 by omega)).still
        dsimp only [F,C,cost]
        simp only [Trial.append]
        by_cases hit : begins a w
        · rw [indicator_yes hit,mul_one]
          obtain ⟨v,rfl⟩ := hit
          rw [List.length_cons] at len
          rw [Nat.mul_succ] at hi
          have ev : v.length+(i-v.length) = i := by omega
          have due := Trial.due.after (n := i-v.length) v
            (by rw [ev]; exact choice : (t.step a).due _)
          have b := chain_due h hd (x++(a::v)) (n := n) due (by omega)
          rw [Trial.cons] at st
          rw [st] at b
          simp only [Trial.cons]
          unfold cost at b
          linarith
        · rw [indicator_no hit,mul_zero,add_zero,← st]
          exact chain_weak h hd _ _ _
      have bound := (next x).upper per
      rw [Law.add,Law.mul] at bound
      change (next x).avg F + C * (next x).prob (begins a) ≤ _ at bound
      change (next x).avg F ≤ _
      have cmp := mul_le_mul_of_nonneg_left ((h x).first a)
        (show 0 ≤ C from mul_nonneg hd (stake_pos _).le)
      unfold C at cmp bound
      linarith

end Law
end Collatz.Interchange
