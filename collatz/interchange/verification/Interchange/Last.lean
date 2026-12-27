module

public import Interchange.Passage

/-! Estimate the age of the last value below n. The endpoint charge
bounds the power on the visitor's last climb, even when that climb
begins part way through the history. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

/-- Three to the suffix cap covers the terminal discrepancy. The other
term uses that even at the last smaller value the visitor's shifted
height is at least half the original start. -/
def price (U : ℝ) (e : ℕ) := 3^e+2*U*(U+1)
def rate (U : ℝ) (e : ℕ) := U * price U e

structure Route (n m i L : ℕ) (U : ℝ) : Prop where
  start : realizes n (ones m)
  le : m ≤ i
  cost : i ≤ odds n i+2
  history : Segment n i L
  band : ∀ r, m ≤ r → r ≤ i+L → 1 ≤ gain n r ∧ gain n r ≤ U
  tall : ∀ r, m ≤ r → r ≤ i+L → 3*(n:ℝ) ≤ val n r
  top : val n (i+L) ≤ U*n

namespace Route

variable {n m i L : ℕ} {U : ℝ} (g : Route n m i L U)
include g

theorem one : 1 ≤ U :=
  let b := g.band i g.le (Nat.le_add_right ..)
  b.1.trans b.2

theorem enough (e : ℕ) : 1 ≤ (3:ℝ)^e ∧ (3:ℝ)^e ≤ price U e ∧ price U e ≤ rate U e := by
  have pos := zero_le_one.trans g.one
  exact ⟨one_le_pow₀ (by norm_num),le_add_of_nonneg_right (by positivity),
    le_mul_of_one_le_left (by unfold price; positivity) g.one⟩

end Route

namespace Pair
variable (p : Pair)

theorem last_price {m i L r e : ℕ} {U : ℝ} (g : Route p.n m i L U)
    (a : p.present r) (lo : i ≤ r) (hi : r ≤ i+L)
    (climb : (p.n:ℝ) ≤ 2*val p.x (p.clock r))
    (endpt : |p.error (i+L)| ≤ (3:ℝ)^e) (big : (3:ℝ)^e < p.n) :
    power (p.k r) ≤ price U e := by
  have pos := zero_le_one.trans g.one
  have endg := (g.band _ (g.le.trans (Nat.le_add_right ..)) le_rfl).1
  have cap := (g.band r (g.le.trans lo) hi).2
  have lower := (abs_le.mp endpt).1
  unfold error at lower
  have upper : p.right (i+L) ≤ (U+1)*p.n := by
    apply (div_le_iff₀ (gain_pos _ _)).mpr
    apply le_trans _ (le_mul_of_one_le_right (by positivity) endg)
    linarith only [big,lower,g.top]
  have high := (div_le_iff₀ (gain_pos _ _)).mp ((p.right_mono a hi).trans upper)
  have limit := high.trans (mul_le_mul_of_nonneg_left cap (by positivity))
  apply le_add_of_nonneg_of_le (by positivity)
  have xp : (0:ℝ) < p.n := by exact_mod_cast g.start.1
  apply le_of_mul_le_mul_right _ xp
  linarith only [limit,mul_le_mul_of_nonneg_left climb (power_pos (p.k r)).le]

theorem low_origin {m i L u : ℕ} {U : ℝ} (g : Route p.n m i L U)
    (v : p.valid) (lo : i ≤ u) (hi : u ≤ i+L)
    (origin : u=i ∨ p.clock u = 0) (small : |p.error u| < p.n) :
    -2 ≤ p.k u := by
  have large := g.tall u (g.le.trans lo) hi
  have lt := (le_abs_self _).trans_lt small
  have pos : (0:ℝ) < p.n := by exact_mod_cast g.start.1
  by_contra! h
  rcases origin with rfl|e
  · have c := p.excessive (i := u) v (by have := g.cost; omega)
    linarith only [large,c,pos,lt]
  · have y : val p.x (p.clock u) ≤ p.n := by
      rw [e]; change (p.x:ℝ)+1 ≤ p.n
      exact_mod_cast v.2.1
    have pe := power_mono (show p.k u ≤ 0 by omega)
    simp only [power,zpow_zero] at pe
    change power (p.k u) ≤ 1 at pe
    have bd := mul_le_mul pe y (val_pos _ _).le zero_le_one
    unfold error at lt
    linarith only [large,bd,pos,lt]


theorem climbed {m i L u e J z : ℕ} {U : ℝ} (g : Route p.n m i L U)
    (test : window (rate U e) J) (large : rate U e*((L:ℝ)+1) < p.n)
    (safe : protectedCut p.n z) (cut : i+L ≤ z) (v : p.valid)
    (a : p.present u) (lo : i ≤ u) (hi : u ≤ i+L) (origin : u=i ∨ p.clock u = 0)
    (climb : ∀ r, u ≤ r → r ≤ i+L → (p.n:ℝ) ≤ 2*val p.x (p.clock r))
    (endpt : |p.error (i+L)| ≤ (3:ℝ)^e) : i+L-u < J := by
  obtain ⟨one,bd,cap⟩ := g.enough e
  have pos := zero_le_one.trans (one.trans (bd.trans cap))
  have big := (bd.trans cap).trans_lt ((le_mul_of_one_le_right pos
    (by simp : (1:ℝ) ≤ (L:ℝ)+1)).trans_lt large)
  have prices (r) (l : u ≤ r) (h : r ≤ i+L) :=
    p.last_price g (p.later a l) (lo.trans l) h (climb r l h) endpt big
  have errors (r) (l : u ≤ r) (h : r ≤ i+L) :
      |p.error r| ≤ rate U e*(↑(i+L-u:ℕ)+1) := by
    have pr := zero_le_one.trans g.one
    refine le_trans (p.error_bound (p.later a l) h pr (one.trans bd) ?_ ?_ (endpt.trans bd)) ?_
    · intro t _ ht
      exact (g.band r (g.le.trans (lo.trans l)) h).2.trans
        (le_mul_of_one_le_right pr (g.band t (by have := g.le; omega) ht).1)
    · exact fun t lt ht => prices t (l.trans lt) ht.le
    · exact mul_le_mul_of_nonneg_left (add_le_add_left
        (by exact_mod_cast Nat.sub_le_sub_left l (i+L)) _) pos
  have small := (errors u le_rfl hi).trans_lt ((mul_le_mul_of_nonneg_left
    (add_le_add_left (show (↑(i+L-u:ℕ):ℝ) ≤ L by exact_mod_cast (by omega : i+L-u ≤ L)) 1)
    pos).trans_lt large)
  apply p.passage test g.history safe v a lo (by omega) cut (p.low_origin g v lo hi origin small)
  intro r lr hr
  exact ⟨((prices r lr (by omega)).trans cap).trans
    (le_mul_of_one_le_right pos (by simp)),errors r lr (by omega)⟩

end Pair

/-- Restart only for the estimate. The witness j and all later
comparisons in the conclusion are on the original visitor clock. -/
theorem Route.recent {m i L n q e J : ℕ} {U : ℝ} {w : Word} (g : Route n m i L U)
    (test : window (rate U e) J) (large : rate U e*((L:ℝ)+1) < n) (long : J ≤ L)
    (safe : protectedCut n (i+L+q))
    (h : realizes (height n (i+L)) (ones q ++ w)) (len : w.length ≤ e) :
    recent n (i+L+q+w.length) (J+q+e) := by
  intro x s hv
  obtain ⟨j,hj,small,later,v,_⟩ := hv.lastBelow
  refine ⟨j,hj,small,later,?_⟩
  by_cases short : s-j ≤ q+w.length
  · omega
  let p := Pair.ofVisit n (i+L+q+w.length) (height x j) (s-j)
  let u := max i (i+L+q+w.length-(s-j))
  have lo : i ≤ u := le_max_left ..
  have hi : u ≤ i+L := by unfold u; omega
  have a : p.present u := by unfold Pair.present p Pair.ofVisit u; dsimp; omega
  have origin : u=i ∨ p.clock u = 0 := by unfold Pair.clock p Pair.ofVisit u; dsimp; omega
  have climb (r) (low : u ≤ r) (high : r ≤ i+L) :
      (p.n:ℝ) ≤ 2*val p.x (p.clock r) := by
    have le : p.clock r ≤ s-j := by
      change ((r:ℤ)+((↑(s-j:ℕ):ℤ)-↑(i+L+q+w.length:ℕ))).toNat ≤ s-j
      omega
    by_cases start : p.clock r = 0
    swap
    · have cost := later (j+p.clock r) (by omega) (by omega)
      rw [height_add] at cost
      change (n:ℝ) ≤ 2*val (height x j) (p.clock r)
      unfold val
      exact_mod_cast (show n ≤ 2*(height (height x j) (p.clock r)+1) by omega)
    have cost := later (j+(p.clock r+1)) (by omega) (by omega)
    rw [height_add,height_succ] at cost
    change (n:ℝ) ≤ 2*val (height x j) (p.clock r)
    unfold val
    suffices n ≤ 2*(height (height x j) (p.clock r)+1) by exact_mod_cast this
    unfold tick at cost
    split at cost <;> omega
  have valid : p.valid := Pair.valid_visit v
  have ep := p.suffix_error valid (p.later a hi) h len (Pair.joint_visit v)
  have bd := p.climbed g test large safe (Nat.le_add_right ..) valid a lo hi origin climb ep
  unfold u at bd
  omega

end Collatz.Interchange
