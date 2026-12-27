module

public import Interchange.Pair

/-! Divide both shifted heights by the original multiplier.
Each side then increases exactly at its own even inputs. These
identities apply on every part of the alignment where both paths
are present. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

open Trial InverseTree

def gain (n i : ℕ) := (3:ℝ)^odds n i/2^i
def val (n i : ℕ) : ℝ := ↑(height n i)+1
def power (k : ℤ) := (3:ℝ)^k

theorem gain_pos (n i : ℕ) : 0 < gain n i := by unfold gain; positivity
theorem val_pos (n i : ℕ) : 0 < val n i := by unfold val; positivity
theorem power_pos (k : ℤ) : 0 < power k := zpow_pos (by norm_num) _
theorem power_mono {a b : ℤ} (h : a ≤ b) : power a ≤ power b := by
  unfold power
  exact zpow_le_zpow_right₀ (by norm_num) h

theorem gain_add (n i r : ℕ) : gain n (i+r) = gain n i*gain (height n i) r := by
  unfold gain
  rw [odds_add,pow_add,pow_add,div_mul_div_comm]

theorem gain_word {n : ℕ} {w : Word} (h : realizes n w) : gain n w.length = slope w := by
  unfold gain
  rw [weight h]; rfl

theorem val_step (n i : ℕ) :
    2*val n (i+1) = if height n i%2 = 1 then 3*val n i else val n i+1 := by
  unfold val
  rw [height_succ]
  split
  · rename_i h
    have e : 2*tick (height n i) = 3*height n i+1 := by
      unfold tick; rw [ite_eq_right (by omega)]; omega
    have h' : (2:ℝ)*tick (height n i) = 3*(height n i:ℝ)+1 := by exact_mod_cast e
    linarith
  · rename_i h
    have e : 2*tick (height n i) = height n i := by
      unfold tick; rw [ite_eq_left (by omega)]; omega
    have h' : (2:ℝ)*tick (height n i) = height n i := by exact_mod_cast e
    linarith

theorem gain_step (n i : ℕ) :
    2*gain n (i+1) = (if height n i%2 = 1 then 3 else 1)*gain n i := by
  rw [gain_add]
  have step (x : ℕ) : 2*gain x 1 = if x%2 = 1 then 3 else 1 := by
    by_cases h : x%2=1 <;> norm_num [gain,odds,forwardBits,h]
  rw [mul_left_comm,step,mul_comm]

namespace Pair
variable (p : Pair)

def left (i : ℕ) := val p.n i / gain p.n i
def right (i : ℕ) := power (p.k i) * val p.x (p.clock i) / gain p.n i
def error (i : ℕ) := val p.n i - power (p.k i)*val p.x (p.clock i)

theorem normalized (i : ℕ) : p.left i - p.right i = p.error i / gain p.n i := by
  unfold left right error
  rw [sub_div]

theorem factor_pos (k : ℤ) : 0 < (factor k : ℝ) := by unfold factor; positivity

theorem power_eq (k : ℤ) : (factor (-k) : ℝ)*power k = (factor k:ℝ) := by
  unfold factor power
  push_cast
  rw [← zpow_natCast,← zpow_add₀ (by norm_num),
    show (↑(-k).toNat:ℤ)+k = ↑k.toNat by omega,zpow_natCast]

theorem error_eq (i : ℕ) :
    ((p.pairAt i).z : ℝ) = (factor (-(p.k i)):ℝ)*p.error i := by
  unfold pairAt state error val
  dsimp only
  push_cast
  rw [mul_sub,← mul_assoc,power_eq]

theorem error_fit {i R b : ℕ} (h : |p.error i| ≤ 2^(6*R)*(3:ℝ)^b) :
    fits R b (p.pairAt i) := by
  have cmp := mul_le_mul_of_nonneg_right h (factor_pos (-(p.k i))).le
  have id : |p.error i| * (factor (-(p.k i)):ℝ) = |((p.pairAt i).z:ℝ)| := by
    rw [p.error_eq,abs_mul,abs_of_pos (factor_pos _),mul_comm]
  rw [id] at cmp
  unfold fits
  change _ ≤ (2:ℤ)^(6*R)*3^(↑b:ℤ).toNat*factor (-(p.k i))
  rw [Int.toNat_natCast]
  exact_mod_cast cmp

theorem left_step (i : ℕ) :
    p.left (i+1) = p.left i + if height p.n i%2 = 1 then 0 else 1/gain p.n i := by
  have lv := val_step p.n i
  have lg := gain_step p.n i
  have a := gain_pos p.n i
  have b := gain_pos p.n (i+1)
  unfold left
  split_ifs at lv lg ⊢ <;> field_simp <;>
    nlinarith only [congrArg (fun z => z*gain p.n i) lv,
      congrArg (fun z => z*val p.n i) lg,lg]

theorem right_eq (i : ℕ) :
    p.right i = power p.saving *
      (val p.x (p.clock i) / gain p.x (p.clock i)) * ((2:ℝ)^i/(2:ℝ)^p.clock i) := by
  unfold right k gain power
  simp only [zpow_add₀ (by norm_num : (3:ℝ) ≠ 0),zpow_sub₀ (by norm_num : (3:ℝ) ≠ 0),
    zpow_natCast]
  field_simp


theorem right_step {i : ℕ} (a : p.present i) :
    p.right (i+1) = p.right i +
      if height p.x (p.clock i)%2 = 1 then 0 else power (p.k i)/gain p.n i := by
  have st := (Pair.mk p.x 0 0 0).left_step (p.clock i)
  change val p.x (p.clock i+1) / gain p.x (p.clock i+1) =
    val p.x (p.clock i) / gain p.x (p.clock i) +
      (if height p.x (p.clock i)%2 = 1 then 0 else 1/gain p.x (p.clock i)) at st
  rw [right_eq,right_eq,p.clock_add a,st,pow_succ,pow_succ 2 (p.clock i)]
  split
  · simp only [add_zero]; field_simp
  · unfold gain power k
    simp only [zpow_add₀ (by norm_num : (3:ℝ) ≠ 0),zpow_sub₀ (by norm_num : (3:ℝ) ≠ 0),
      zpow_natCast]
    field_simp

theorem k_step {i : ℕ} (a : p.present i) :
    p.k (i+1) = p.k i + (height p.n i%2:ℕ) - (height p.x (p.clock i)%2:ℕ) := by
  have inc (n i : ℕ) : odds n (i+1) = odds n i+height n i%2 := by
    rw [odds_add]
    by_cases h : height n i%2=1
    · simp [odds,forwardBits,h]
    · simp [odds,forwardBits,show height n i%2=0 by omega]
  unfold k
  rw [p.clock_add a,inc,inc p.x]
  omega

theorem left_mono {i j : ℕ} (le : i ≤ j) : p.left i ≤ p.left j := by
  induction j,le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [left_step]
    apply ih.trans
    split
    · exact le_of_eq (add_zero _).symm
    · exact le_add_of_nonneg_right (div_nonneg (by norm_num) (gain_pos _ _).le)

theorem right_mono {i j : ℕ} (a : p.present i) (le : i ≤ j) : p.right i ≤ p.right j := by
  induction j,le using Nat.le_induction with
  | base => exact le_rfl
  | succ j l ih =>
    rw [right_step _ (p.later a l)]
    apply ih.trans
    split
    · exact le_of_eq (add_zero _).symm
    · exact le_add_of_nonneg_right (div_nonneg (power_pos _).le (gain_pos _ _).le)


theorem left_sum {i j : ℕ} {C : ℝ} (le : i ≤ j) (pos : 0 ≤ C)
    (bound : ∀ r, i ≤ r → r < j → 1 ≤ C * gain p.n r) :
    p.left j ≤ p.left i + (↑(j-i : ℕ):ℝ)*C := by
  induction j,le using Nat.le_induction with
  | base => simp
  | succ j l ih =>
    have prev := ih fun r lo hi => bound r lo (by omega)
    have last := (div_le_iff₀ (gain_pos _ _)).mpr (bound _ l (by omega))
    rw [left_step,show j+1-i=j-i+1 by omega,Nat.cast_succ]
    split <;> linarith

theorem right_sum {i j : ℕ} {C : ℝ} (a : p.present i) (le : i ≤ j) (pos : 0 ≤ C)
    (bound : ∀ r, i ≤ r → r < j → power (p.k r) ≤ C * gain p.n r) :
    p.right j ≤ p.right i + (↑(j-i : ℕ):ℝ)*C := by
  induction j,le using Nat.le_induction with
  | base => simp
  | succ j l ih =>
    have prev := ih fun r lo hi => bound r lo (by omega)
    have last := (div_le_iff₀ (gain_pos _ _)).mpr (bound _ l (by omega))
    rw [right_step _ (p.later a l),show j+1-i=j-i+1 by omega,Nat.cast_succ]
    split <;> linarith

/-- Each clock charges its own zeros. Their difference at a cut
is bounded by the larger of the two remaining totals and the
terminal discrepancy in the same units. -/
theorem error_bound {i j : ℕ} {C A : ℝ} (a : p.present i) (le : i ≤ j)
    (pos : 0 ≤ C) (one : 1 ≤ A)
    (ratio : ∀ r, i ≤ r → r ≤ j → gain p.n i ≤ C * gain p.n r)
    (gap : ∀ r, i ≤ r → r < j → power (p.k r) ≤ A)
    (endpt : |p.error j| ≤ A) :
    |p.error i| ≤ C*A*(↑(j-i : ℕ)+1) := by
  have g := gain_pos p.n i
  have pa : 0 ≤ A := by linarith
  let c := C*A/gain p.n i
  have pc : 0 ≤ c := div_nonneg (mul_nonneg pos pa) g.le
  have b (r) (l : i ≤ r) (u : r ≤ j) : A ≤ c*gain p.n r := by
    unfold c
    rw [div_mul_eq_mul_div,le_div_iff₀ g]
    linarith only [mul_le_mul_of_nonneg_right (ratio r l u) pa]
  have lt := p.left_sum le pc (fun r l u => one.trans (b r l u.le))
  have rt := p.right_sum a le pc (fun r l u => (gap r l u).trans (b r l u.le))
  have lj := p.left_mono le
  have rj := p.right_mono a le
  have endb : |p.left j-p.right j| ≤ c := by
    rw [p.normalized,abs_div,abs_of_pos (gain_pos _ _),div_le_iff₀ (gain_pos _ _)]
    exact endpt.trans (b _ le le_rfl)
  have both : |p.left i-p.right i| ≤ (↑(j-i : ℕ)+1)*c := by
    obtain ⟨neg,plus⟩ := abs_le.mp endb
    apply abs_le.mpr
    constructor <;> linarith
  rw [p.normalized,abs_div,abs_of_pos g] at both
  unfold c at both
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right g,mul_comm _ (C*A)] at both
  exact both

end Pair
end Collatz.Interchange
