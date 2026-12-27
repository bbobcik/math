module

public import Interchange.Clock
public import Mathlib.Tactic.Linarith

/-! A trial is defined for any integer pair, whether or not a
visitor realizes it. For actual heights X and Y its second coordinate
is 3^(max (−k) 0) (X+1) − 3^(max k 0) (Y+1).
At a parity difference only the first coordinate matters to the
contraction estimate. -/
@[expose] public section
namespace Collatz.Interchange

structure Trial where
  k : ℤ
  z : ℤ
  deriving DecidableEq

namespace Trial

def factor (k : ℤ) := (3 : ℤ)^k.toNat
def delta (k : ℤ) := factor (-k) - factor k
def state (k : ℤ) (x y : ℕ) : Trial :=
  ⟨k, factor (-k)*(x+1) - factor k*(y+1)⟩

def same (t : Trial) := 2 ∣ t.z
instance (t : Trial) : Decidable t.same := by unfold same; infer_instance

def step (t : Trial) (a : Bool) : Trial :=
  if t.same then
    ⟨t.k, (if a then 3*t.z else t.z+delta t.k)/2⟩
  else if a then
    ⟨t.k+1, (if 0 ≤ t.k then 3*(t.z-factor t.k) else t.z-1)/2⟩
  else
    ⟨t.k-1, (if t.k ≤ 0 then 3*(t.z+factor (-t.k)) else t.z+1)/2⟩

def advance (t : Trial) (w : Word) : Trial := w.foldl step t

@[simp] theorem nil (t : Trial) : t.advance [] = t := rfl
@[simp] theorem cons (t : Trial) (a : Bool) (w : Word) :
    t.advance (a::w) = (t.step a).advance w := rfl
theorem append (t : Trial) (u v : Word) :
    t.advance (u++v) = (t.advance u).advance v := List.foldl_append

theorem drift (t : Trial) (w : Word) :
    t.k - w.length ≤ (t.advance w).k ∧ (t.advance w).k ≤ t.k + w.length := by
  induction w generalizing t with
  | nil => simp
  | cons a w ih =>
    obtain ⟨lo,hi⟩ := ih (t.step a)
    have st : t.k-1 ≤ (t.step a).k ∧ (t.step a).k ≤ t.k+1 := by
      unfold step
      split_ifs <;> simp only <;> omega
    rw [cons,List.length_cons]
    omega

theorem factor_odd (k : ℤ) : factor k % 2 = 1 := by
  unfold factor
  induction k.toNat with
  | zero => decide
  | succ n ih => rw [pow_succ,Int.mul_emod,ih]; decide

theorem parity (k : ℤ) (x y : ℕ) :
    (state k x y).same ↔ x%2 = y%2 := by
  have p (j : ℤ) (u : ℕ) : (factor j*(↑u+1))%2 = ((↑u:ℤ)+1)%2 := by
    rw [Int.mul_emod,factor_odd,one_mul,Int.emod_emod]
  unfold state same
  have h := p (-k) x
  have l := p k y
  dsimp only
  omega

private theorem inc (k : ℤ) (h : 0 ≤ k) :
    factor (k+1) = 3*factor k ∧ factor (-k) = 1 ∧ factor (-(k+1)) = 1 := by
  unfold factor
  rw [show (k+1).toNat = k.toNat+1 by omega,pow_succ',
    show (-k).toNat = 0 by omega,show (-(k+1)).toNat = 0 by omega,pow_zero]
  exact ⟨rfl,rfl,rfl⟩

private theorem up (k : ℤ) (x y : ℕ) (a : x%2 = 1) (b : y%2 = 0) :
    (state k x y).step true = state (k+1) (tick x) (tick y) := by
  have h : ¬ (state k x y).same := by rw [parity]; omega
  have ax : 2*((tick x:ℤ)+1) = 3*((x:ℤ)+1) := by unfold tick; rw [ite_eq_right (by omega)]; omega
  have by' : 2*((tick y:ℤ)+1) = (y:ℤ)+2 := by unfold tick; rw [ite_eq_left b]; omega
  rw [step,ite_eq_right h,ite_eq_left rfl]
  simp only [state,mk.injEq,true_and]
  by_cases hk : 0 ≤ k
  · obtain ⟨e,f,g⟩ := inc k hk
    erw [ite_eq_left hk,e,f,g]
    have w := congrArg (fun z => factor k*z) by'
    apply Int.ediv_eq_of_eq_mul_right (by decide : (2:ℤ) ≠ 0)
    nlinarith only [ax,w]
  · obtain ⟨e,f,g⟩ := inc (-(k+1)) (by omega)
    rw [show -(k+1)+1 = -k by omega] at e g
    rw [neg_neg] at f g
    erw [ite_eq_right hk,e,f,g]
    have w := congrArg (fun z => factor (-(k+1))*z) ax
    apply Int.ediv_eq_of_eq_mul_right (by decide : (2:ℤ) ≠ 0)
    nlinarith only [by',w]

private theorem down (k : ℤ) (x y : ℕ) (a : x%2 = 0) (b : y%2 = 1) :
    (state k x y).step false = state (k-1) (tick x) (tick y) := by
  have h : ¬ (state k x y).same := by rw [parity]; omega
  have ax : 2*((tick x:ℤ)+1) = (x:ℤ)+2 := by unfold tick; rw [ite_eq_left a]; omega
  have by' : 2*((tick y:ℤ)+1) = 3*((y:ℤ)+1) := by unfold tick; rw [ite_eq_right (by omega)]; omega
  rw [step,ite_eq_right h,ite_eq_right (by decide : false ≠ true)]
  simp only [state,mk.injEq,true_and]
  by_cases hk : k ≤ 0
  · obtain ⟨e,f,g⟩ := inc (-k) (by omega)
    rw [show -k+1 = -(k-1) by omega] at e g
    rw [neg_neg] at f g
    erw [ite_eq_left hk,e,f,g]
    have w := congrArg (fun z => factor (-k)*z) ax
    apply Int.ediv_eq_of_eq_mul_right (by decide : (2:ℤ) ≠ 0)
    nlinarith only [by',w]
  · obtain ⟨e,f,g⟩ := inc (k-1) (by omega)
    rw [show k-1+1 = k by omega] at e g
    erw [ite_eq_right hk,e,f,g]
    have w := congrArg (fun z => factor (k-1)*z) by'
    apply Int.ediv_eq_of_eq_mul_right (by decide : (2:ℤ) ≠ 0)
    nlinarith only [ax,w]

/-- One step on actual heights agrees with the symbolic rule.
Both parities are those of the inputs before the step. -/
theorem actual (k : ℤ) (x y : ℕ) :
    (state k x y).step (decide (x%2=1)) =
      state (k + (x%2 : ℕ) - (y%2 : ℕ)) (tick x) (tick y) := by
  by_cases odd : x%2 = 1
  · rw [decide_eq_true odd,odd]
    by_cases b : y%2 = 0
    · rw [b,Nat.cast_zero,sub_zero,Nat.cast_one,up k x y odd b]
    have by' : y%2 = 1 := by omega
    rw [by',add_sub_cancel_right,step,ite_eq_left ((parity ..).mpr (by omega))]
    have ax : 2*((tick x:ℤ)+1) = 3*((x:ℤ)+1) := by unfold tick; rw [ite_eq_right (by omega)]; omega
    have ay : 2*((tick y:ℤ)+1) = 3*((y:ℤ)+1) := by unfold tick; rw [ite_eq_right b]; omega
    simp only [state,mk.injEq,true_and,↓reduceIte]
    apply Int.ediv_eq_of_eq_mul_right (by decide : (2:ℤ) ≠ 0)
    nlinarith only [congrArg (fun z => factor (-k)*z) ax,congrArg (fun z => factor k*z) ay]
  · have ev : x%2 = 0 := by omega
    rw [decide_eq_false odd,ev,Nat.cast_zero,add_zero]
    by_cases b : y%2 = 1
    · rw [b,Nat.cast_one,down k x y ev b]
    have by' : y%2 = 0 := by omega
    rw [by',Nat.cast_zero,sub_zero,step,ite_eq_left ((parity ..).mpr (by omega))]
    have ax : 2*((tick x:ℤ)+1) = (x:ℤ)+2 := by unfold tick; rw [ite_eq_left ev]; omega
    have ay : 2*((tick y:ℤ)+1) = (y:ℤ)+2 := by unfold tick; rw [ite_eq_left by']; omega
    simp only [state,mk.injEq,true_and,Bool.false_eq_true,↓reduceIte,delta]
    apply Int.ediv_eq_of_eq_mul_right (by decide : (2:ℤ) ≠ 0)
    nlinarith only [congrArg (fun z => factor (-k)*z) ax,congrArg (fun z => factor k*z) ay]

theorem along (k : ℤ) (x y l : ℕ) :
    (state k x y).advance (InverseTree.forwardBits l x) =
      state (k + odds x l - odds y l) (height x l) (height y l) := by
  induction l generalizing k x y with
  | zero => simp [odds,InverseTree.forwardBits,height]
  | succ l ih =>
    rw [InverseTree.forwardBits_succ,cons,actual,ih]
    have cost (z : ℕ) : odds z (l+1) = odds (tick z) l + z%2 := by
      by_cases h : z%2=1
      · simp [odds,InverseTree.forwardBits_succ,h]
      · simp [odds,InverseTree.forwardBits_succ,show z%2 = 0 by omega]
    rw [cost x,cost y]
    congr 1
    omega

end Trial
end Collatz.Interchange
