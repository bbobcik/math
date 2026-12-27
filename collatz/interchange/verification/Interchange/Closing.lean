module

public import Interchange.Obstruction

/-! Completing a prescribed positive shift. At equal remaining
durations let k be the visitor's excess of remaining ones and
b = 3^k Y − X. The construction below works entirely with the
integer numerators. It needs no convergence assertion about Y. -/
@[expose] public section
namespace Collatz.Interchange

def closes (k b : ℕ) (w : Word) : Prop :=
  ∃ v : Word, v.length = w.length ∧ v.count true = w.count true + k ∧
    num w = num v + 3^w.count true*b

theorem closes.zz {w : Word} {k b u : ℕ} (h : closes k u w) (a : 2*u = b) :
    closes k b (false::w) := by
  obtain ⟨v,l,p,e⟩ := h
  refine ⟨false::v,by simp [l],by simp [p],?_⟩
  simp [num,e,← a]
  ring

theorem closes.zo {w : Word} {k b u : ℕ} (h : closes k u w) (a : 2*u = b+3^k) :
    closes (k+1) b (false::w) := by
  obtain ⟨v,l,p,e⟩ := h
  refine ⟨true::v,by simp [l],by simp [p,add_assoc],?_⟩
  simp [num,e,p,pow_add]
  nlinarith only [congrArg (fun z => 3^w.count true*z) a]

theorem closes.oz {w : Word} {k b u : ℕ} (h : closes (k+1) u w) (a : 2*u+1 = 3*b) :
    closes k b (true::w) := by
  obtain ⟨v,l,p,e⟩ := h
  refine ⟨false::v,by simp [l],by simp [p]; omega,?_⟩
  simp [num,e,pow_succ]
  nlinarith only [congrArg (fun z => 3^w.count true*z) a]

theorem closes.oo {w : Word} {k b u : ℕ} (h : closes k u w) (a : 2*u+1 = 3*b+3^k) :
    closes k b (true::w) := by
  obtain ⟨v,l,p,e⟩ := h
  refine ⟨true::v,by simp [l],by simp [p]; omega,?_⟩
  simp [num,e,p,pow_succ,pow_add]
  nlinarith only [congrArg (fun z => 3^w.count true*z) a]

@[simp] theorem zeros_weight (t : ℕ) : (zeros t).count true = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => change (false::zeros t).count true = 0; simp [ih]
@[simp] theorem zeros_len (t : ℕ) : (zeros t).length = t := by simp [zeros]
@[simp] theorem zeros_num (t : ℕ) : num (zeros t) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => change num (false::zeros t) = 0; simp [num,ih]

/-- At gap zero, a block of t zeros followed by a one trades places
with a visitor one followed by t zeros. The new excess in value is u. -/
theorem closes.trade {w : Word} {b u t : ℕ} (h : closes 0 u w)
    (a : 3*b+1 = 2^t*(2*u+1)) : closes 0 b (zeros t ++ true::w) := by
  obtain ⟨v,l,p,e⟩ := h
  refine ⟨true::(zeros t ++ v),by simp [l,add_assoc],by simp [p],?_⟩
  simp [num_append,num,e,p,pow_succ]
  nlinarith only [congrArg (fun z => 3^w.count true*z) a]

private theorem split_twos (n : ℕ) (pos : 0 < n) :
    ∃ t u : ℕ, n = 2^t*(2*u+1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n%2 = 1
    · exact ⟨0,n/2,by rw [pow_zero,one_mul]; omega⟩
    obtain ⟨t,u,e⟩ := ih (n/2) (by omega) (by omega)
    exact ⟨t+1,u,by rw [pow_succ',mul_assoc,← e]; omega⟩

private theorem pieces (t : ℕ) (w : Word) (h : tailWord w) :
    tailWord (zeros (t+1) ++ true::w) := by
  induction t with
  | zero => exact tail_pair h
  | succ t ih => exact tail_zero ih

/-- Each new one costs a factor of at least 4/3 in the initial
difference, except for the last one which closes at zero. -/
theorem close_equal (b : ℕ) : ∃ w, tailWord w ∧ closes 0 b w ∧
    (b = 0 ∨ 3*4^w.count true ≤ 4*3^w.count true*b) := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases h : b = 0
    · subst b
      exact ⟨[],tail_nil,⟨[],rfl,rfl,rfl⟩,Or.inl rfl⟩
    by_cases even : b%2 = 0
    · obtain ⟨w,hw,hc,hb⟩ := ih (b/2) (by omega)
      refine ⟨_,tail_zero hw,hc.zz (by omega),Or.inr ?_⟩
      simp only [List.count_cons,beq_iff_eq,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
      exact (hb.resolve_left (by omega)).trans (Nat.mul_le_mul_left _ (by omega))
    obtain ⟨t,u,e⟩ := split_twos ((3*b+1)/2) (by omega)
    have du : 2*u+1 ≤ (3*b+1)/2 := by rw [e]; exact Nat.le_mul_of_pos_left _ (by positivity)
    obtain ⟨w,hw,hc,hb⟩ := ih u (by omega)
    have eq : 3*b+1 = 2^(t+1)*(2*u+1) := by rw [pow_succ',mul_assoc,← e]; omega
    by_cases hu : u = 0
    · subst u
      have empty : closes 0 0 [] := ⟨[],rfl,rfl,rfl⟩
      refine ⟨_,pieces t _ tail_nil,empty.trade eq,Or.inr ?_⟩
      simp
      omega
    refine ⟨_,pieces t _ hw,hc.trade eq,Or.inr ?_⟩
    simp [pow_succ]
    have hb' := hb.resolve_left hu
    have hu' := Nat.mul_le_mul_left (3^w.count true) (show 4*u ≤ 3*b by omega)
    nlinarith only [hb',hu']

end Collatz.Interchange
