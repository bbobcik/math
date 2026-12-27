module

public import Interchange.Windows
public import Interchange.Affine
public import Interchange.Allowance

/-! Transfer a successful visitor word from one positive lift to any
other. Divisibility uses the native price. The two strict comparisons
use separate bounds on the additive terms. -/
@[expose] public section
namespace Collatz.Interchange

theorem same_residue {n m : ℕ} {w : Word} (a : realizes n w) (b : realizes m w) :
    n ≡ m [MOD 2^w.length] := by
  apply Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 2 3 by decide).pow
    w.length (w.count true))
  apply Nat.ModEq.add_right_cancel' (num w)
  rw [← affine a,← affine b]
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm

/-- All corresponding heights agree modulo three to the power of
the original odd count. This uses the coprimality of two and three. -/
theorem same_endpoint {n m : ℕ} {w : Word} (a : realizes n w) (b : realizes m w) :
    height n w.length ≡ height m w.length [MOD 3^w.count true] := by
  apply Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 3 2 by decide).pow
    (w.count true) w.length)
  rw [affine a,affine b]
  exact Nat.ModEq.add
    ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm) (Nat.ModEq.refl _)

/-- Taking a different lift preserves integral solvability. A strictly
positive solution is automatic if the new endpoint dominates the offset. -/
theorem new_visitor {n m x : ℕ} {w v : Word} (a : realizes n w) (b : realizes m w)
    (h : realizes x v) (hit : height n w.length = height x v.length)
    (cost : v.count true ≤ w.count true) (big : num v < 2^v.length*height m w.length) :
    ∃ y, realizes y v ∧ height m w.length = height y v.length := by
  have congr := (same_endpoint a b).of_dvd (pow_dvd_pow 3 cost)
  rw [hit] at congr
  have eq := congr.mul_left (2^v.length)
  rw [affine h] at eq
  have zero : 3^v.count true*x + num v ≡ num v [MOD 3^v.count true] := by
    simp
  obtain ⟨y,hy⟩ := (Nat.modEq_iff_dvd' big.le).mp (zero.symm.trans eq)
  have he : 2^v.length*height m w.length = 3^v.count true*y + num v := by omega
  have pos : 0 < y := by
    by_contra! h0
    rw [show y = 0 by omega,mul_zero] at he
    omega
  obtain ⟨bits,goal⟩ := (affine_iff v y _).mp he
  exact ⟨y,⟨pos,bits⟩,goal.symm⟩

/-- Clear the denominators at a joint endpoint. The ratio of the two
slopes is 3^a / 2^t with a and t the differences of weights and lengths. -/
private theorem joint {n x : ℕ} {w v : Word} (h : realizes n w) (r : realizes x v)
    (meet : height n w.length = height x v.length) (len : v.length ≤ w.length) :
    3^w.count true*n + num w = 2^(w.length-v.length)*(3^v.count true*x + num v) := by
  rw [← affine h,← affine r,meet,← mul_assoc,← pow_add,Nat.sub_add_cancel len]

private theorem direction {n x c A B a t D : ℕ} (hc : 0 < c) (small : x < n)
    (offset : D*B < c*n) (jointEq : (c*3^a)*n+A = 2^t*(c*x+B))
    (sep : ¬ near D t) :
    (D+1)*3^a ≤ D*2^t := by
  have upper : D*3^a ≤ (D+1)*2^t := by
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < c*n by exact Nat.mul_pos hc (Nat.zero_lt_of_lt small))
    calc
      _ = D*(c*3^a*n) := by ring
      _ ≤ D*(c*3^a*n+A) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      _ = 2^t*(D*(c*x+B)) := by rw [jointEq,mul_left_comm]
      _ ≤ 2^t*(D*(c*n)+c*n) := by
        rw [mul_add D]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left c small.le)) offset.le)
      _ = _ := by ring
  have h : D*3^a < (D-1)*2^t := lt_of_not_ge (fun z => sep ⟨a,z,upper⟩)
  have pos : 0 < D := by by_contra! z; rw [show D=0 by omega] at h; simp at h
  have le : 3^a ≤ 2^t := Nat.le_of_mul_le_mul_left
    (h.le.trans (Nat.mul_le_mul_right _ (Nat.sub_le D 1))) pos
  have eq : D*2^t = (D-1)*2^t+2^t := by rw [← Nat.succ_mul,show (D-1).succ = D by omega]
  rw [Nat.succ_mul]
  omega

private theorem smaller {m y c A B a t D : ℕ}
    (offset : D*A < c*3^a*m) (jointEq : c*3^a*m+A = 2^t*(c*y+B))
    (dir : (D+1)*3^a ≤ D*2^t) : y < m := by
  by_contra! le
  have low : (D+1)*3^a*(c*m) ≤ D*(c*3^a*m+A) := by
    apply (Nat.mul_le_mul_right _ dir).trans
    rw [jointEq,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_left c le).trans (Nat.le_add_right _ _)))
  nlinarith only [low,offset]

/-- A visitor of duration at most S can be transferred across all
positive lifts. Both starts have to be large enough for the short words.
Only the destination lift needs a bound on the long offset. -/
theorem transfer {n m x s S D : ℕ} {w : Word} (a : realizes n w) (b : realizes m w)
    (h : visit n w.length x s) (hs : s ≤ S) (len : S ≤ w.length)
    (sep : ¬ near D (w.length-s)) (big : D*2^S < n)
    (endpt : 3^S ≤ height m w.length)
    (offset : D*num w < 3^w.count true*m) :
    ∃ y, visit m w.length y s := by
  obtain ⟨hx,sm,e,cost⟩ := h
  let v := InverseTree.forwardBits s x
  have lv : v.length = s := InverseTree.forwardBits_length _ _
  have path : realizes x v := ⟨hx,by rw [lv]⟩
  have pw := weight a
  have pv := weight path
  rw [lv] at pv
  rw [pw,pv] at cost
  rw [← lv] at e
  have bound : num v < 3^v.count true*2^v.length := by
    have eq := shift_identity v
    have inc := offset_bound v
    have count := bit_counts v
    have z := Nat.mul_le_mul_left (3^v.count true)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show v.count false ≤ v.length by omega))
    have pos : 0 < 2^v.length := by positivity
    omega
  have maxP := (show v.count true ≤ S from (List.count_le_length.trans (lv.le.trans hs)))
  have large := bound.trans_le (by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide) maxP).trans endpt) :
      3^v.count true*2^v.length ≤ 2^v.length*height m w.length)
  obtain ⟨y,vy,ey⟩ := new_visitor a b path e cost large
  have e₁ := joint a path e (lv.le.trans (hs.trans len))
  have e₂ := joint b vy ey (lv.le.trans (hs.trans len))
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le cost
  rw [hk,pow_add,lv] at e₁ e₂
  rw [hk,pow_add] at offset
  have small : D*num v < 3^v.count true*n := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ bound.le)
    rw [mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left ((Nat.mul_le_mul_left D
      (Nat.pow_le_pow_right (by decide) (lv.le.trans hs))).trans_lt big) (by positivity)
  have dir := direction (by positivity) sm small e₁ sep
  have low := smaller offset e₂ dir
  have price := weight vy
  rw [lv] at price ey
  exact ⟨y,vy.1,low,ey,by rw [price,weight b]; exact cost⟩

end Collatz.Interchange
