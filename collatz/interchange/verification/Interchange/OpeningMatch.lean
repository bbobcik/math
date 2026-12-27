module

public import Interchange.Growth

/-! A bounded discrepancy at the opening of a sufficiently long
run forces an exact match. An excessive negative gap is ruled out
first by growth. The signed separation estimate then applies to
the entire earlier part of the visitor, without trimming. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

theorem lower_val (n i : ℕ) : gain n i*((n:ℝ)+1) ≤ val n i := by
  let p : Pair := ⟨n,0,0,0⟩
  have e := p.left_mono (Nat.zero_le i)
  have st : p.left 0 = (n:ℝ)+1 := by simp [p,Pair.left,gain,odds,InverseTree.forwardBits,val,height]
  rw [st] at e
  rw [mul_comm]
  exact (le_div_iff₀ (gain_pos n i)).mp e

theorem val_run {n m : ℕ} (a : realizes n (ones m)) :
    val n m = ((3:ℝ)/2)^m*(n+1) := by
  rw [div_pow,div_mul_eq_mul_div,eq_div_iff (by positivity),mul_comm]
  unfold val
  exact_mod_cast run_eq a

theorem gap_saving {o i d : ℕ} (lo : i < o+d) :
    2 * (3:ℝ)^(o+d) / 2^(o+d) ≤ (3:ℝ)^d*(3^o/2^i) := by
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) lo
  rw [pow_succ'] at he
  rw [pow_add 3]
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (3:ℝ)^o*3^d)]

namespace Pair
variable (p : Pair)

theorem excessive {i : ℕ} (valid : p.valid)
    (low : p.k i < (odds p.n i:ℤ)-i) : val p.n i ≤ 2*p.error i := by
  have cap := p.budget (i := i) valid
  have le := odds_le p.n i
  let d := (-(p.k i)).toNat
  have eq : p.k i = -(↑d:ℤ) := by unfold d; omega
  have growth := val_bound
    (show odds p.x (p.clock i) ≤ odds p.n i + d by omega)
  have l := gap_saving (show i < odds p.n i + d by omega)
  have upper : 2*power (p.k i)*val p.x (p.clock i) ≤ val p.n i := by
    have e : (p.x:ℝ)+1 ≤ p.n+1 := by exact_mod_cast Nat.add_le_add_right valid.2.1.le 1
    have actual := lower_val p.n i
    rw [div_pow] at growth
    unfold power
    rw [eq,zpow_neg,zpow_natCast]
    have c := mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ (p.x:ℝ)+1)
    have b := mul_le_mul_of_nonneg_left e (gain_pos p.n i).le
    have f := mul_le_mul_of_nonneg_left (b.trans actual) (by positivity : 0 ≤ (3:ℝ)^d)
    unfold gain at f
    rw [mul_div_assoc] at c
    rw [mul_assoc,inv_mul_eq_div,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [growth,c,f]
  unfold error
  linarith

theorem exact_at_opening {m H : ℕ} (valid : p.valid) (a : realizes p.n (ones m))
    (large : 2^(2*m)*H^2 ≤ 8^(m-(p.k m).toNat))
    (price : 2^m*H ≤ 3^(m-(p.k m).toNat))
    (ge : 0 ≤ p.k m) (small : |p.error m|+1 ≤ (H:ℝ)) :
    p.error m = 0 ∧ 0 < p.k m := by
  let d := (p.k m).toNat
  let l := p.clock m
  let y := p.x
  have he : p.k m = (d:ℤ) := by omega
  have paid := p.budget (i := m) valid
  have orig := weight a
  rw [ones_len,ones_weight] at orig
  have le : odds y l + d ≤ m := by
    unfold y l
    omega
  obtain ⟨u,hu⟩ := run_dvd a
  have op : height p.n m+1 = 3^m*u := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^m by positivity)
    rw [run_eq a,hu,mul_left_comm]
  let b := 3^(m-d-odds y l)*u
  have t : 3^odds y l*b = 3^(m-d)*u := by
    unfold b
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega)]
  have de : p.error m = (3:ℝ)^d * ((3^odds y l*b:ℕ) - (val y l : ℝ)) := by
    rw [error,he,power,zpow_natCast,t]
    have v : val p.n m = (3:ℝ)^m*u := by unfold val; exact_mod_cast op
    push_cast
    rw [v,mul_sub,← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega)]
  have zero : 0 < u := Nat.pos_of_mul_pos_left (show 0 < 2^m*u by rw [← hu]; omega)
  have gy : y+1 ≤ 2^m*u := by have := valid.2.1; unfold y; omega
  have comp : |((3^odds y l*b:ℕ):ℝ)-val y l|+1 ≤ (H:ℝ) := by
    rw [de,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 3^d)] at small
    exact le_trans (add_le_add_left (le_mul_of_one_le_left (abs_nonneg _)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))) _) small
  have upper : height y l+1 ≤ 3^odds y l*b+H := by
    unfold val at comp
    have e := neg_le_abs (((3^odds y l*b:ℕ):ℝ) - (↑(height y l)+1))
    exact_mod_cast (show (height y l:ℝ)+1 ≤ ((3^odds y l*b:ℕ):ℝ)+H by linarith only [e,comp])
  have lower : 3^odds y l*b ≤ height y l+H := by
    unfold val at comp
    have e := le_abs_self (((3^odds y l*b:ℕ):ℝ) - (↑(height y l)+1))
    exact_mod_cast (show ((3^odds y l*b:ℕ):ℝ) ≤ (height y l:ℝ)+H by linarith only [e,comp])
  have cost : (y+1)*H ≤ 3^odds y l*b := by
    rw [t]
    exact (Nat.mul_le_mul_right _ gy).trans (by rw [mul_right_comm]; exact Nat.mul_le_mul_right u price)
  have sq : H^2*(y+1)^2 ≤ 8^odds y l*b^2 := by
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left gy 2)).trans
    unfold b
    rw [mul_pow,mul_pow,← mul_assoc,← mul_assoc]
    apply Nat.mul_le_mul_right
    rw [← pow_mul,Nat.mul_comm m,mul_comm (H^2)]
    apply large.trans
    have comp := Nat.pow_le_pow_left (by decide : 8 ≤ 3^2) (m-d-odds y l)
    rw [← pow_mul,Nat.mul_comm 2,pow_mul] at comp
    have res := Nat.mul_le_mul_left (8^odds y l) comp
    rw [← pow_add,Nat.add_sub_of_le (by omega)] at res
    exact res
  have got := isolate (C := 1) (R := H) (A := H) (b := b) valid.1 (by decide)
    (by simpa using upper) lower (by simpa using cost) sq
  have eq : p.error m = 0 := by
    rw [de,← got,val]
    push_cast
    ring
  refine ⟨eq,?_⟩
  by_contra! h
  have vz := val_bound (show odds p.x (p.clock m) ≤ m by omega)
  rw [error,val_run a,show p.k m = 0 by omega,power,zpow_zero,one_mul] at eq
  have lt : (p.x:ℝ)+1 < p.n+1 := by exact_mod_cast Nat.succ_lt_succ valid.2.1
  linarith only [eq,vz,mul_lt_mul_of_pos_left lt (by positivity : (0:ℝ) < (3/2)^m)]

end Pair
end Collatz.Interchange
