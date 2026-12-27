module

public import Interchange.Last

/-! An opening match fixes the initial normalized heights. Each
subsequent increase of the gap requires a positive charge on the
visitor side. Thus even a visitor who repeatedly returned below n
has only a linear allowance on the intervening history. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

def matchRate (U : ℝ) (i e : ℕ) := 3^i+3*U*((i:ℝ)+1+3^e)

namespace Pair
variable (p : Pair)

theorem at_opening {n t x s i j m : ℕ}
    (r : realizes n (ones m)) (hi : i ≤ m) (hm : m ≤ t)
    (v : visit n t x s) (h : aligned n t x s i j) :
    let a := ofVisit n t x s
    a.present m ∧ a.error m = 0 ∧ 0 < a.k m ∧ a.k m ≤ m := by
  obtain ⟨y,b,gt,le,late,span,hit,cost⟩ := first_run r hi hm v h
  obtain ⟨pr,cl⟩ := present_visit n t x s m y hm late span
  have eq : (ofVisit n t x s).k m = b := by
    have d := odds_add n m (t-m)
    have d' := odds_add x y (s-y)
    rw [Nat.add_sub_of_le hm] at d
    rw [Nat.add_sub_of_le late] at d'
    rw [k,cl]; unfold ofVisit; dsimp; omega
  refine ⟨pr,?_,by rw [eq]; omega,by rw [eq]; omega⟩
  rw [error,cl,eq,power,zpow_natCast,sub_eq_zero]
  change val n m = _ * val x y
  unfold val
  exact_mod_cast hit

/-- Between an exact opening match and the last tested block boundary,
each side's total charges are controlled by those on the original side
plus the possible terminal discrepancy. -/
theorem charges {m i L e : ℕ} {U : ℝ} (g : Route p.n m i L U)
    (a : p.present m) (start : p.error m = 0)
    (endpt : |p.error (i+L)| ≤ (3:ℝ)^e) :
    let S := (i:ℝ)+L+3^e
    ∀ r, m ≤ r → r ≤ i+L →
      |p.error r| ≤ U*S ∧
      (r < i+L → height p.x (p.clock r)%2 ≠ 1 → power (p.k r) ≤ U*S) := by
  have le := g.le.trans (Nat.le_add_right i L)
  have init := p.normalized m
  rw [start,zero_div,sub_eq_zero] at init
  have lt := p.left_sum le zero_le_one
    (fun r l h => by rw [one_mul]; exact (g.band _ l h.le).1)
  have lim : (↑(i+L-m:ℕ):ℝ) ≤ (i:ℝ)+L := by exact_mod_cast Nat.sub_le (i+L) m
  have diff : |p.left (i+L)-p.right (i+L)| ≤ (3:ℝ)^e := by
    rw [normalized,abs_div,abs_of_pos (gain_pos _ _),div_le_iff₀ (gain_pos _ _)]
    exact endpt.trans (le_mul_of_one_le_right (by positivity) (g.band _ le le_rfl).1)
  have neg := (abs_le.mp diff).1
  dsimp only
  intro r l h
  have up := (g.band _ l h).2
  have lr := p.left_mono l
  have rr := p.right_mono a l
  have fin := p.left_mono h
  have fin' := p.right_mono (p.later a l) h
  have pos : (0:ℝ) ≤ 3^e := by positivity
  have cap := mul_le_mul_of_nonneg_right up (by positivity : 0 ≤ (i:ℝ)+L+3^e)
  constructor
  · have cmp : |p.left r-p.right r| ≤ (i:ℝ)+L+3^e := by
      apply abs_le.mpr
      constructor <;> linarith
    rw [normalized,abs_div,abs_of_pos (gain_pos _ _),div_le_iff₀ (gain_pos _ _),mul_comm] at cmp
    exact cmp.trans cap
  · intro step even
    have inc := p.right_mono (p.later a (l.trans (Nat.le_succ r))) step
    rw [right_step _ (p.later a l),ite_eq_right even] at inc
    apply le_trans _ cap
    rw [mul_comm,← div_le_iff₀ (gain_pos _ _)]
    linarith


theorem match_cost {m i L e : ℕ} {U : ℝ} (g : Route p.n m i L U)
    (a : p.present m) (start : p.error m = 0) (k0 : p.k m ≤ m)
    (endpt : |p.error (i+L)| ≤ (3:ℝ)^e) (r) (lo : m ≤ r) (hi : r ≤ i+L) :
    power (p.k r) ≤ matchRate U i e*((L:ℝ)+1) ∧
    |p.error r| ≤ matchRate U i e*((L:ℝ)+1) := by
  let S := (i:ℝ)+L+3^e
  have pos := zero_le_one.trans g.one
  have up : 3^i+3*U*S ≤ matchRate U i e*((L:ℝ)+1) := by
    have le : S ≤ ((i:ℝ)+1+3^e)*((L:ℝ)+1) := by
      unfold S
      nlinarith only [show (0:ℝ) ≤ i*(L:ℝ) by positivity,
        show (0:ℝ) ≤ 3^e*(L:ℝ) by positivity]
    unfold matchRate
    linarith only [mul_le_mul_of_nonneg_left le (show 0 ≤ 3*U by positivity),
      show 0 ≤ (3:ℝ)^i*L by positivity]
  have pay := p.charges g a start endpt
  have cost : 0 ≤ U*S := by unfold S; positivity
  have money : (0:ℝ) ≤ 3^i := by positivity
  refine ⟨le_trans ?_ up, ((pay _ lo hi).1.trans (le_trans ?_ up))⟩
  swap
  · change U*S ≤ _
    linarith only [cost,money]
  induction r,lo using Nat.le_induction with
  | base =>
    have b := power_mono (k0.trans (Int.ofNat_le.mpr g.le))
    rw [power,power,zpow_natCast] at b
    apply b.trans
    linarith only [cost]
  | succ r l ih =>
    by_cases dec : p.k (r+1) ≤ p.k r
    · exact (power_mono dec).trans (ih (by omega))
    have step := p.k_step (p.later a l)
    have even : height p.x (p.clock r)%2 ≠ 1 := by omega
    have eq : p.k (r+1) = p.k r+1 := by omega
    have hit : power (p.k r) ≤ U*S := (pay r l (by omega)).2 hi even
    have h : power (p.k (r+1)) = power (p.k r)*3 := by
      rw [eq,power,power,zpow_add₀ (by norm_num),zpow_one]
    linarith only [h,hit,money]

end Pair

theorem Route.miss {m i L n q e J : ℕ} {U : ℝ} {w : Word} (g : Route n m i L U)
    (test : window (matchRate U i e) J) (long : J ≤ L)
    (safe : protectedCut n (i+L+q))
    (h : realizes (height n (i+L)) (ones q ++ w)) (len : w.length ≤ e)
    {x s : ℕ} (v : visit n (i+L+q+w.length) x s) :
    ∀ r ≤ m, ¬ ∃ j, aligned n (i+L+q+w.length) x s r j := by
  rintro r hr ⟨j,hj⟩
  let p := Pair.ofVisit n (i+L+q+w.length) x s
  have mi := g.le
  obtain ⟨a,init,pos,top⟩ := Pair.at_opening g.start hr (by omega) v hj
  have valid : p.valid := Pair.valid_visit v
  have ep := p.suffix_error valid (p.later a (by omega)) h len (Pair.joint_visit v)
  have low : -2 ≤ p.k i := by
    have d := p.zero_limit a mi
    have cap := g.cost
    have b := odds_le p.n m
    change 0 < p.k m at pos
    change i ≤ odds p.n i+2 at cap
    omega
  exact long.not_gt (p.passage test g.history safe valid (p.later a mi)
    le_rfl le_rfl (Nat.le_add_right ..) low
    (fun t l b => p.match_cost g a init top ep t (mi.trans l) b.le))

end Collatz.Interchange
