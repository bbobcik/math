module

public import Interchange.OpeningExclusion
public import Interchange.Selection

/-! Uniform comparison of actual heights with the word multiplier.
All bounds are at the original start, including those used to
transfer a decision from one lift to every other lift. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

structure Band (n m t : ℕ) (H C : ℝ) : Prop where
  start : 1 < n
  whole : ∀ r ≤ t, 1 ≤ gain n r ∧ gain n r ≤ C
  strict : ∀ r, 0 < r → r ≤ t → 1 < gain n r
  floor : ∀ r, m ≤ r → r ≤ t → H ≤ gain n r

theorem gain_run {n m : ℕ} (a : realizes n (ones m)) {r : ℕ} (h : r ≤ m) :
    gain n r = ((3:ℝ)/2)^r := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [ones_add] at a
  have eq := weight (split_word.mp a).1
  rw [ones_len,ones_weight] at eq
  rw [gain,eq,div_pow]

theorem crude_upper {n i j l : ℕ} (a : i ≤ j) (b : j ≤ i+l) :
    gain n j ≤ gain n i*2^l := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [gain_add]
  apply mul_le_mul_of_nonneg_left _ (gain_pos _ _).le
  have u := (slope_range (w := InverseTree.forwardBits s (height n i)) (n := l)
    (by rw [InverseTree.forwardBits_length]; omega)).2
  unfold slope at u
  rw [InverseTree.forwardBits_length] at u
  exact u

theorem gain_zero (n : ℕ) : gain n 0 = 1 := by simp [gain,odds,InverseTree.forwardBits]

namespace Band

variable {n m t : ℕ} {H C : ℝ} (b : Band n m t H C)
include b

theorem one : 1 ≤ C := (b.whole 0 (Nat.zero_le _)).1.trans (b.whole 0 (Nat.zero_le _)).2

theorem estimate {r : ℕ} (h : r ≤ t) :
    gain n r*n ≤ (height n r:ℝ) ∧ (height n r:ℝ) ≤ gain n r*((n:ℝ)+(t+1)) := by
  let p : Pair := ⟨n,0,0,0⟩
  have low := lower_val n r
  have up := p.left_sum (Nat.zero_le r) zero_le_one
    (fun s _ hi => by rw [one_mul]; exact (b.whole s (hi.le.trans h)).1)
  have st : p.left 0 = (n:ℝ)+1 := by simp [p,Pair.left,gain_zero,val,height]
  rw [st,Nat.sub_zero,mul_one] at up
  have hi := (div_le_iff₀ (gain_pos _ _)).mp up
  change val n r ≤ ((n:ℝ)+1+r)*gain n r at hi
  unfold val at low hi
  have one := (b.whole r h).1
  have l := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr h) (gain_pos n r).le
  constructor <;> linarith

theorem above : above n t := by
  refine ⟨b.start,fun r h l => ?_⟩
  have pos : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt b.start)
  exact_mod_cast (lt_mul_of_one_lt_left pos (b.strict r h l)).trans_le (b.estimate l).1

theorem top (big : (t:ℝ)+1 < n) {r : ℕ} (h : r ≤ t) : val n r ≤ 3*C*n := by
  have high := (b.estimate h).2.trans (mul_le_mul_of_nonneg_right
    (b.whole r h).2 (by positivity))
  have pos := zero_le_one.trans b.one
  unfold val
  linarith only [high,mul_lt_mul_of_pos_left big (zero_lt_one.trans_le b.one),
    b.one,mul_nonneg pos (Nat.cast_nonneg (α := ℝ) t)]

theorem inBand (big : (t:ℝ)+1 < n) : inBand n m t H (3*C) := by
  intro r l h
  have top := b.top big h
  unfold val at top
  exact ⟨(mul_le_mul_of_nonneg_right (b.floor r l h) (by positivity)).trans
    (b.estimate h).1,by linarith⟩

theorem close {ε : ℝ} (big : C*((t:ℝ)+1) < ε*n) {r : ℕ} (h : r ≤ t) :
    gain n r ≤ (height n r:ℝ)/n ∧ (height n r:ℝ)/n < gain n r+ε := by
  have pos : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt b.start
  rw [le_div_iff₀ pos,div_lt_iff₀ pos]
  exact ⟨(b.estimate h).1,by linarith only [big,(b.estimate h).2,
    mul_le_mul_of_nonneg_right (b.whole r h).2 (show 0 ≤ (t:ℝ)+1 by positivity)]⟩

end Band

theorem Band.offset {n m t : ℕ} {H C : ℝ} (b : Band n m t H C)
    {w : Word} (h : realizes n w) (len : w.length = t) :
    num w ≤ 3^w.count true*(t+1) := by
  subst t
  have cmp := (b.estimate le_rfl).2
  rw [gain_word h,slope,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm] at cmp
  have le : 2^w.length*height n w.length ≤ 3^w.count true*(n+(w.length+1)) :=
    by exact_mod_cast cmp
  rw [affine h,mul_add] at le
  exact Nat.le_of_add_le_add_left le

theorem Band.suffix {n m t q e : ℕ} {H C : ℝ} (b : Band n m t H C)
    (mt : m ≤ t) (pos : 1 < H) (h : realizes (height n t) (ones q)) (long : 2*e ≤ q) :
    Band n m (t+q+e) H (C*2^(q+e)) := by
  have low (r : ℕ) (l : t ≤ r) (u : r ≤ t+q+e) : H ≤ gain n r := by
    refine (b.floor _ mt le_rfl).trans ?_
    by_cases early : r ≤ t+q
    · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [gain_add,gain_run h (by omega : s ≤ q)]
      exact le_mul_of_one_le_right (gain_pos _ _).le (one_le_pow₀ (by norm_num))
    have big : (2:ℝ)^e ≤ (3/2:ℝ)^q := by
      apply le_trans _ (pow_le_pow_right₀ (by norm_num) long)
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^e)
    have bd := crude_ratio (n := n) (show t+q ≤ r by omega) u
    rw [gain_add,gain_run h le_rfl,mul_comm (gain n t)] at bd
    exact (mul_le_mul_of_nonneg_right big (gain_pos _ _).le).trans bd
  refine ⟨b.start,?_,?_,?_⟩
  · intro r hr
    rcases le_total r t with l|l
    · exact ⟨(b.whole r l).1,(b.whole r l).2.trans
        (le_mul_of_one_le_right (zero_le_one.trans b.one) (one_le_pow₀ (by norm_num)))⟩
    exact ⟨pos.le.trans (low r l hr),(crude_upper l (by rw [← add_assoc]; exact hr)).trans
      (mul_le_mul_of_nonneg_right (b.whole t le_rfl).2 (by positivity))⟩
  · intro r l h
    exact (le_total r t).elim (b.strict r l) (fun d => pos.trans_le (low _ d h))
  · intro r l h
    exact (le_total r t).elim (b.floor r l) (fun d => low _ d h)

theorem Band.weaken {n m t : ℕ} {H C H' C' : ℝ} (b : Band n m t H C)
    (lo : H' ≤ H) (hi : C ≤ C') : Band n m t H' C' :=
  ⟨b.start,fun r h => ⟨(b.whole r h).1,(b.whole r h).2.trans hi⟩,b.strict,
    fun r l h => lo.trans (b.floor r l h)⟩

end Collatz.Interchange
