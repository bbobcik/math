module

public import Interchange.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Finite choices of parity records. Only the expectation and the
set of possible outcomes are needed. All laws below are obtained
from single words by mixing, concatenation and conditioning. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

open Classical

def indicator (P : Prop) : ℝ := if P then 1 else 0
@[simp] theorem indicator_yes {P : Prop} (h : P) : indicator P = 1 := ite_eq_left h
@[simp] theorem indicator_no {P : Prop} (h : ¬ P) : indicator P = 0 := ite_eq_right h
theorem indicator_le (P : Prop) : indicator P ≤ 1 := by unfold indicator; split <;> norm_num
theorem indicator_pos (P : Prop) : 0 ≤ indicator P := by unfold indicator; split <;> norm_num

structure Law where
  ok : Word → Prop
  avg : (Word → ℝ) → ℝ
  const : ∀ a, avg (fun _ => a) = a
  add : ∀ f g, avg (fun w => f w + g w) = avg f + avg g
  mul : ∀ c f, avg (fun w => c*f w) = c*avg f
  mono : ∀ {f g}, (∀ w, ok w → f w ≤ g w) → avg f ≤ avg g

namespace Law

variable (D : Law)

theorem upper {f : Word → ℝ} {a : ℝ} (h : ∀ w, D.ok w → f w ≤ a) : D.avg f ≤ a :=
  (D.mono (g := fun _ => a) h).trans_eq (D.const a)

theorem lower {f : Word → ℝ} {a : ℝ} (h : ∀ w, D.ok w → a ≤ f w) : a ≤ D.avg f :=
  (D.const a).symm.trans_le (D.mono (f := fun _ => a) h)

theorem agree {f g : Word → ℝ} (h : ∀ w, D.ok w → f w = g w) : D.avg f = D.avg g :=
  le_antisymm (D.mono fun w v => (h w v).le) (D.mono fun w v => (h w v).ge)

theorem exists_word : ∃ w, D.ok w := by
  by_contra! h
  have t := D.upper (f := fun _ => 1) (a := 0) fun w hw => False.elim (h w hw)
  rw [D.const] at t
  exact one_pos.not_ge t

def prob (P : Word → Prop) := D.avg fun w => indicator (P w)

theorem range (P : Word → Prop) : 0 ≤ D.prob P ∧ D.prob P ≤ 1 :=
  ⟨D.lower (fun _ _ => indicator_pos _),D.upper (fun _ _ => indicator_le _)⟩

theorem complement (P : Word → Prop) : D.prob P + D.prob (fun w => ¬ P w) = 1 := by
  unfold prob
  rw [← D.add,← D.const 1]
  apply D.agree
  intro w _
  by_cases h : P w <;> simp [h]

theorem part {P Q : Word → Prop} (h : ∀ w, D.ok w → P w → Q w) : D.prob P ≤ D.prob Q := by
  apply D.mono
  intro w hw
  by_cases p : P w
  · rw [indicator_yes p,indicator_yes (h w hw p)]
  · rw [indicator_no p]; exact indicator_pos _

theorem union (P Q : Word → Prop) :
    D.prob (fun w => P w ∨ Q w) ≤ D.prob P + D.prob Q := by
  unfold prob
  rw [← D.add]
  apply D.mono
  intro w _
  by_cases p : P w <;> by_cases q : Q w <;> norm_num [p,q]

theorem cover {α : Type} (l : List α) (P : α → Word → Prop) {b : ℝ}
    (h : ∀ i ∈ l, D.prob (P i) ≤ b) :
    D.prob (fun w => ∃ i ∈ l, P i w) ≤ l.length*b := by
  induction l with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,zero_mul]
    exact D.upper fun w _ => by simp
  | cons a l ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_*b)]
    have un := D.union (P a) (fun w => ∃ i ∈ l, P i w)
    simpa only [List.mem_cons,or_and_right,exists_or,exists_eq_left] using
      un.trans (add_le_add (h a (List.mem_cons_self ..)) (ih fun i e => h i (List.mem_cons_of_mem _ e)))

theorem markov (P : Word → Prop) (f : Word → ℝ) {a : ℝ}
    (nonneg : ∀ w, D.ok w → 0 ≤ f w) (h : ∀ w, D.ok w → P w → a ≤ f w) :
    a * D.prob P ≤ D.avg f := by
  unfold prob
  rw [← D.mul]
  apply D.mono
  intro w v
  by_cases hw : P w
  · rw [indicator_yes hw,mul_one]; exact h w v hw
  · rw [indicator_no hw,mul_zero]; exact nonneg w v

def point (w : Word) : Law where
  ok v := v = w
  avg f := f w
  const _ := rfl
  add _ _ := rfl
  mul _ _ := rfl
  mono h := h w rfl

def mix (p : ℝ) (low : 0 ≤ p) (high : p ≤ 1) (A B : Law) : Law where
  ok w := A.ok w ∨ B.ok w
  avg f := p*A.avg f+(1-p)*B.avg f
  const a := by rw [A.const,B.const]; ring
  add f g := by rw [A.add,B.add]; ring
  mul c f := by rw [A.mul,B.mul]; ring
  mono h := add_le_add
    (mul_le_mul_of_nonneg_left (A.mono fun w a => h w (.inl a)) low)
    (mul_le_mul_of_nonneg_left (B.mono fun w b => h w (.inr b)) (sub_nonneg.mpr high))

/-- The next choice may depend on the entire preceding word. -/
def join (E : Word → Law) : Law where
  ok w := ∃ u v, D.ok u ∧ (E u).ok v ∧ w = u ++ v
  avg f := D.avg (fun u => (E u).avg fun v => f (u ++ v))
  const a := by simp only [Law.const]
  add f g := by simp only [Law.add]
  mul c f := by simp only [Law.mul]
  mono h := D.mono fun u hu => (E u).mono fun v hv => h _ ⟨u,v,hu,hv,rfl⟩

def keep (P : Word → Prop) (pos : 0 < D.prob P) : Law where
  ok w := D.ok w ∧ P w
  avg f := D.avg (fun w => indicator (P w)*f w) / D.prob P
  const a := by
    simp only [mul_comm _ a,D.mul]
    exact (div_eq_iff pos.ne').mpr rfl
  add f g := by simp only [mul_add,D.add,add_div]
  mul c f := by simp only [mul_left_comm _ c,D.mul,mul_div_assoc]
  mono h := div_le_div_of_nonneg_right (D.mono fun w hw => by
    by_cases v : P w
    · simpa only [indicator_yes v,one_mul] using h w ⟨hw,v⟩
    · simp [v]) pos.le


theorem keep_bound {P : Word → Prop} (pos : 0 < D.prob P) (f : Word → ℝ)
    (nonneg : ∀ w, D.ok w → 0 ≤ f w) :
    (D.keep P pos).avg f ≤ D.avg f / D.prob P := by
  apply div_le_div_of_nonneg_right _ pos.le
  exact D.mono fun w hw => mul_le_of_le_one_left (nonneg w hw) (indicator_le _)

theorem keep_prob {P : Word → Prop} (pos : 0 < D.prob P) (Q : Word → Prop) :
    D.prob Q ≤ (D.keep P pos).prob Q + D.prob (fun w => ¬ P w) := by
  let f := fun w => indicator (P w)*indicator (Q w)
  have bd : D.avg f ≤ (D.keep P pos).prob Q :=
    le_div_self (D.lower (fun w _ => mul_nonneg (indicator_pos _) (indicator_pos _)))
      pos (D.range P).2
  apply le_trans _ (add_le_add_left bd _)
  unfold prob
  rw [← D.add]
  apply D.mono
  intro w _
  by_cases p : P w <;> by_cases q : Q w <;> norm_num [p,q,f]

/-- A fixed number of blocks chosen successively from a given past. -/
def chain (next : Word → Law) (past : Word) : ℕ → Law
  | 0 => point []
  | n+1 => (next past).join fun w => chain next (past ++ w) n

theorem chain_add (next : Word → Law) (past : Word) (n m : ℕ) (f : Word → ℝ) :
    (chain next past (n+m)).avg f =
      (chain next past n).avg (fun w =>
        (chain next (past ++ w) m).avg fun v => f (w++v)) := by
  induction n generalizing past f with
  | zero => simp [chain,point]
  | succ n ih =>
    rw [Nat.succ_add,chain,chain]
    simp only [join,ih,List.append_assoc]

theorem chain_ok (next : Word → Law) (past : Word) (n m : ℕ) (w : Word) :
    (chain next past (n+m)).ok w ↔
      ∃ u v, (chain next past n).ok u ∧ (chain next (past++u) m).ok v ∧ w=u++v := by
  induction n generalizing past w with
  | zero => simp [chain,point]
  | succ n ih =>
    rw [Nat.succ_add,chain,chain]
    constructor
    · rintro ⟨u,v,hu,hv,rfl⟩
      obtain ⟨z,t,hz,ht,rfl⟩ := (ih _ _).mp hv
      exact ⟨u++z,t,⟨u,z,hu,hz,rfl⟩,by simpa only [List.append_assoc] using ht,
        (List.append_assoc ..).symm⟩
    · rintro ⟨_,v,⟨u,z,hu,hz,rfl⟩,hv,rfl⟩
      exact ⟨u,z++v,hu,(ih _ _).mpr ⟨z,v,hz,by simpa only [List.append_assoc] using hv,rfl⟩,
        List.append_assoc ..⟩

end Law
end Collatz.Interchange
