module

public import Interchange.Preparation

/-! A match at a possibly nonpositive terminal gap. The comparison
at the other end of the aligned word costs at most 3^e, where e is
the original number of zeros. The run length is immaterial. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

open InverseTree

theorem affine_range {n j l : ℕ} (a : 0 < n) :
    gain (height n j) l * val n j ≤ val n (j+l) ∧
    val n (j+l) ≤ gain (height n j) l * (val n j+2^(l-odds (height n j) l)) := by
  let w := forwardBits l (height n j)
  have len : w.length = l := forwardBits_length ..
  have h : realizes (height n j) w := ⟨height_pos a _,by rw [len]⟩
  have eq := shifted_affine h
  have f := bit_counts w
  rw [len] at eq f
  have he : l-odds (height n j) l = w.count false := by change l-w.count true = _; omega
  have step : 2^l * val n (j+l) = 3^w.count true * val n j + shifted w := by
    unfold val
    rw [height_add]
    exact_mod_cast eq
  have bd : (shifted w:ℝ) ≤ 3^w.count true*2^w.count false := by
    exact_mod_cast (Nat.le_add_right _ _).trans (offset_bound w)
  rw [he,gain]
  change 3^w.count true / (2:ℝ)^l * _ ≤ _ ∧ _ ≤ 3^w.count true / (2:ℝ)^l * _
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity),
    le_div_iff₀ (by positivity),mul_comm (val n _),step]
  constructor <;> linarith

namespace Pair
variable (p : Pair)

theorem gap_end {i l : ℕ} (a : p.present i) :
    p.k (i+l) = p.k i + ↑(odds (height p.n i) l) - ↑(odds (height p.x (p.clock i)) l) := by
  unfold k
  rw [p.clock_add a,odds_add,odds_add p.x]
  omega

theorem end_factor {i l : ℕ} (a : p.present i) :
    power (p.k (i+l))*gain (height p.x (p.clock i)) l =
      gain (height p.n i) l * power (p.k i) := by
  rw [p.gap_end a]
  simp only [power,gain,zpow_add₀ (by norm_num : (3:ℝ) ≠ 0),
    zpow_sub₀ (by norm_num : (3:ℝ) ≠ 0),zpow_natCast]
  field_simp

theorem terminal {i l e : ℕ} (valid : p.valid) (a : p.present i)
    (zeros : l ≤ odds (height p.n i) l + e)
    (match0 : p.error (i+l) = 0) (low : p.k (i+l) ≤ 0) :
    p.k i ≤ e ∧ |p.error i| ≤ (3:ℝ)^e := by
  let f := l-odds (height p.x (p.clock i)) l
  have count := p.gap_end (l := l) a
  have le := odds_le (height p.x (p.clock i)) l
  have gap : p.k i + (f:ℤ) ≤ e := by omega
  refine ⟨by omega,?_⟩
  have fac : power (p.k i) * 2^f ≤ (3:ℝ)^e := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 3) f)
      (power_pos _).le).trans
    have := power_mono gap
    simpa only [power,zpow_add₀ (by norm_num : (3:ℝ) ≠ 0),zpow_natCast] using this
  have init : (2:ℝ)^(l-odds (height p.n i) l) ≤ 3^e :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 3) _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨lo,hi⟩ := affine_range (j := i) (l := l) (valid.1.trans valid.2.1)
  obtain ⟨lowY,hiY⟩ := affine_range (j := p.clock i) (l := l) valid.1
  have left := mul_le_mul_of_nonneg_left lowY (power_pos (p.k (i+l))).le
  have right := mul_le_mul_of_nonneg_left hiY (power_pos (p.k (i+l))).le
  rw [error,p.clock_add a,sub_eq_zero] at match0
  rw [← mul_assoc,p.end_factor a,← match0,mul_assoc] at left right
  have g := gain_pos (height p.n i) l
  have u := le_of_mul_le_mul_left (lo.trans right) g
  have v := le_of_mul_le_mul_left (left.trans hi) g
  unfold error
  unfold f at fac
  apply abs_le.mpr
  constructor <;> linarith only [u,v,fac,init]

/-- At the end of a run of q ones a nonpositive shift requires a
real visitor already present q steps earlier. -/
theorem backed_up {n i q x s d : ℕ} (orig : realizes (height n i) (ones q))
    (above : n ≤ height n i) (small : x < n)
    (eq : height x s+1 = 3^d*(height n (i+q)+1)) : q ≤ s := by
  by_contra! h
  have g := allowance ((odds_le x s).trans h.le)
  have eq' : height n (i+q)+1 ≤ height x s+1 := by
    rw [eq]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have b := (Nat.mul_le_mul_left (2^q) eq').trans g
  rw [height_add,run_eq orig] at b
  have := Nat.le_of_mul_le_mul_left b (by positivity)
  omega

end Pair
end Collatz.Interchange
