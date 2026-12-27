module

public import Interchange.Endpoint

/-! Protect the historical cut against all nonpositive shifts. The
first exclusion is uniform along the bounded history. The second uses
the two preparatory zeros to bound the gap back to the opening. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

def allowanceAtEntry : ℝ := 2^19200*3^threshold*(horizon+1:ℝ)
def maxPrice : ℝ := 3^(threshold+2)
def openingBound (F : ℕ) : ℝ :=
  2^F*(1+maxPrice+allowanceAtEntry)*(F+1:ℝ)+1

theorem maxPrice_ge : 1 ≤ maxPrice := one_le_pow₀ (by norm_num)
theorem entry_nonneg : 0 ≤ allowanceAtEntry := by unfold allowanceAtEntry; positivity

/-- All estimates refer to the unshortened original path. The
multiplier bound C may depend on the fixed opening and preparation. -/
def Guard (n m P Q L : ℕ) (C : ℝ) : Prop :=
  realizes n (ones m) ∧ realizes (height n m) (prepare P Q) ∧
  Segment n (m+(P+Q+3)) L ∧ forces P ∧ threshold ≤ Q ∧
  (∃ H : ℕ, openingBound (P+Q+3) ≤ H ∧ 3*(threshold+2)+2*H ≤ m) ∧
  0 < C ∧
  (∀ i, m ≤ i → i ≤ m+(P+Q+3)+L → (maxPrice+2)*n ≤ val n i) ∧
  (∀ i j, m ≤ i → i ≤ j → j ≤ m+(P+Q+3)+L → gain n i ≤ C * gain n j) ∧
  C*maxPrice*((m+(P+Q+3)+L:ℕ)+1:ℝ) < n

namespace Pair
variable (p : Pair)

theorem power_limit {k : ℤ} (h : k ≤ ↑(threshold+2:ℕ)) : power k ≤ maxPrice := by
  apply (power_mono h).trans
  rw [power,zpow_natCast]; exact le_rfl

theorem guarded {m P Q L : ℕ} {C : ℝ} (g : Guard p.n m P Q L C)
    (valid : p.valid) (atN : p.present (m+(P+Q+3)+L))
    (gap : p.k (m+(P+Q+3)+L) ≤ 0) (endpt : |p.error (m+(P+Q+3)+L)| ≤ 1) :
    False := by
  obtain ⟨init,prep,history,force,tail,opening,pos,tall,ratio,large⟩ := g
  let F := P+Q+3
  let i := m+F
  let N := i+L
  have mi : m ≤ i := Nat.le_add_right ..
  have iN : i ≤ N := Nat.le_add_right ..
  have origin := init.1
  have entry : 3^threshold ∣ height p.n i+1 := by
    unfold i
    rw [height_add]
    exact prep_end prep tail
  have cap (u) (a : p.present u) (lo : i ≤ u) (hi : u ≤ N) : p.k u < threshold :=
    p.gap_limit history origin a lo hi entry gap endpt
  have all (u) (a : p.present u) (lo : m ≤ u) (hi : u ≤ N) :
      p.k u ≤ ↑(threshold+2:ℕ) := by
    rcases le_total i u with left|right
    · have := cap u a left hi
      omega
    · have := cap i (p.later a right) le_rfl iN
      have q := p.prep_cap prep a lo right
      change p.k u ≤ p.k i+2 at q
      omega
  have small (u) (a : p.present u) (lo : m ≤ u) (hi : u ≤ N) : |p.error u| < p.n := by
    have pr := maxPrice_ge
    apply lt_of_le_of_lt (p.error_bound a hi pos.le pr
      (fun r l h => ratio u r lo l h) (fun r l h => power_limit
        (all _ (p.later a l) (lo.trans l) h.le)) (endpt.trans pr))
    apply lt_of_le_of_lt _ large
    exact mul_le_mul_of_nonneg_left (add_le_add_left (by exact_mod_cast Nat.sub_le N u) _)
      (mul_nonneg pos.le (zero_le_one.trans pr))
  have start : p.present m := by
    by_contra absent
    let r := (-p.lag).toNat
    change p.present N at atN
    unfold present at absent atN
    have lo : m ≤ r := by omega
    have hi : r ≤ N := by omega
    have hr : p.present r := by unfold present; omega
    have ck : p.clock r = 0 := by unfold clock; omega
    have pr := power_limit (all r hr lo hi)
    have y : val p.x (p.clock r) ≤ p.n := by
      rw [ck]; change (p.x:ℝ)+1 ≤ p.n
      exact_mod_cast valid.2.1
    have high := tall r lo hi
    have big := mul_le_mul pr y (val_pos _ _).le (zero_le_one.trans maxPrice_ge)
    have lt := (le_abs_self _).trans_lt (small r hr lo hi)
    unfold error at lt
    linarith only [high,big,lt,show (0:ℝ) < p.n by exact_mod_cast origin]
  have low : 0 ≤ p.k m := by
    by_contra! h
    have eq := weight init
    rw [ones_len,ones_weight] at eq
    have cmp := p.excessive (i := m) valid (by rw [eq]; omega)
    have big := tall m le_rfl (mi.trans iN)
    have lt := (le_abs_self _).trans_lt (small m start le_rfl (mi.trans iN))
    linarith only [cmp,big,lt,mul_le_mul_of_nonneg_right maxPrice_ge
      (by positivity : 0 ≤ (p.n:ℝ))]
  have atI := p.later start mi
  have upperI := cap i atI le_rfl iN
  have lowerI : -(threshold:ℤ) ≤ p.k i := by
    have c := p.prep_cap prep start le_rfl mi
    change p.k m ≤ p.k i+2 at c
    have z : 2 ≤ threshold := by unfold threshold; have := level_large 1; omega
    omega
  have ev : |p.error i| ≤ allowanceAtEntry :=
    p.near_end history origin atI le_rfl iN entry gap endpt lowerI
  have hp := maxPrice_ge
  have ap := entry_nonneg
  have atM : |p.error m|+1 ≤ openingBound F := by
    have c := p.error_bound start mi (C := 2^F) (A := 1+maxPrice+allowanceAtEntry)
      (by positivity) (by linarith) (fun r l h => crude_ratio l h)
      (fun r l h => (power_limit (all _ (p.later start l) l (h.le.trans iN))).trans (by linarith))
      (ev.trans (by linarith))
    rw [show i-m=F by omega] at c
    exact add_le_add_left c _
  obtain ⟨H,bd,len⟩ := opening
  have limit := all m start le_rfl (mi.trans iN)
  obtain ⟨a,b⟩ := small_prices (m := m) (d := (p.k m).toNat) (H := H) (by omega)
  obtain ⟨e,pos⟩ := p.exact_at_opening valid init a b low (atM.trans bd)
  exact p.cannot_match prep force start upperI e pos

end Pair

theorem Guard.protect {n m P Q L q : ℕ} {C : ℝ} (g : Guard n m P Q L C)
    (a : realizes (height n (m+(P+Q+3)+L)) (ones q)) :
    protectedCut n (m+(P+Q+3)+L+q) := by
  let i := m+(P+Q+3)+L
  let t := i+q
  intro x s d px small paid eq
  change odds x s ≤ odds n t + d at paid
  change height x s+1 = 3^d*(height n t+1) at eq
  have above : n ≤ height n i := by
    obtain ⟨init,_,_,_,_,_,_,tall,_⟩ := g
    have big := tall i (by unfold i; omega) le_rfl
    change (maxPrice+2)*(n:ℝ) ≤ (height n i:ℝ)+1 at big
    have one : (1:ℝ) ≤ n := by exact_mod_cast init.1
    have comp := mul_le_mul_of_nonneg_right maxPrice_ge (by positivity : 0 ≤ (n:ℝ))
    exact_mod_cast (show (n:ℝ) ≤ height n i by linarith only [big,one,comp])
  have dur := Pair.backed_up a above small eq
  let p := Pair.mk n x ((s:ℤ)-t) ((odds x s:ℤ)-odds n t-d)
  have valid : p.valid := ⟨px,small,by unfold p; dsimp; omega⟩
  have atI : p.present i := by unfold Pair.present p t; dsimp; omega
  have atT : p.clock t = s := by unfold Pair.clock p; dsimp; omega
  have gap : p.k t = -(d:ℤ) := by rw [Pair.k,atT]; unfold p; dsimp; omega
  have meet : p.error t = 0 := by
    have e : val x s = (3:ℝ)^d * val n t := by unfold val; exact_mod_cast eq
    rw [Pair.error,gap,atT,power,zpow_neg,zpow_natCast]
    change val n t - _ * val x s = _
    rw [e,inv_mul_cancel_left₀ (by positivity),sub_self]
  have wt := weight a
  rw [ones_len,ones_weight] at wt
  change odds (height n i) q = q at wt
  have hz : p.k t ≤ 0 := by omega
  have h := p.terminal (l := q) (e := 0) valid atI (by change q ≤ odds (height n i) q + 0; omega)
    meet hz
  rw [pow_zero,Nat.cast_zero] at h
  exact p.guarded g valid atI h.1 h.2

end Collatz.Interchange
