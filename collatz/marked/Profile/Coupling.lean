import Profile.Tracking

/-!
# One joint law for all thresholds

Start at the short initial segment with the two laws independent.
Append a common block. Match the first proposed word with a true
uniform word at the deeper level by the entire grid history. Keep
the second proposed word unchanged. Conditional distributions of
individual Collatz bits play no part in this construction.

When the label match succeeds, the deterministic tracking lemma applies.
For a failure at the new horizon k+d we allow a discrepancy as large
as k+d, irrespective of how much was changed. Thus only horizons
strictly greater than the threshold can cost anything. We overestimate
the resulting sum by charging all possible integer cuts, even between
blocks. The sum remains rapidly decreasing in the threshold.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open MathFind.Bridge Collatz.Profile.Finite Finset
open scoped Classical

/-- An upper bound for the grid event at threshold v. The initial
partial block is free once v ≥ d. The last charged starting index is
k−1, although true block starts are farther apart. -/
def bill (d : ℕ) (B c : ℝ) (k v : ℕ) : ℝ :=
  ∑ i ∈ range k, if v < i+d then B * rate c i else 0

/-- Every term is nonnegative. -/
theorem bill_nonneg (d : ℕ) {B : ℝ} (hB : 0 < B) (c : ℝ) (k v : ℕ) :
    0 ≤ bill d B c k v := by
  apply sum_nonneg
  intro i _
  split
  · exact mul_nonneg hB.le (rate_pos _ _).le
  · exact le_rfl

/-- A new charge fits in the sum because the first newly available
index is precisely k. -/
theorem bill_step {d : ℕ} (hd : 0 < d) {B : ℝ} (hB : 0 < B) (c : ℝ) (k v : ℕ)
    (hv : v < k+d) :
    bill d B c k v + B * rate c k ≤ bill d B c (k+d) v := by
  have he : bill d B c k v + B * rate c k = bill d B c (k+1) v := by
    rw [bill,bill,sum_range_succ,ite_eq_left hv]
  rw [he]
  apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
  intro i _ _
  split
  · exact mul_nonneg hB.le (rate_pos _ _).le
  · exact le_rfl

/-- At the short initial cut an arbitrary joint law suffices because
no discrepancy larger than d is possible. Use the independent product. -/
theorem initial_joint (r : ℕ) (x : ℤ) (hx : ¬3 ∣ x) :
    Joint r x (tensor (tree r x) (trials r)) := by
  have ht := tree_law r x hx
  have hp := trials_law r
  refine ⟨ht.pos.tensor hp.pos,?_,?_⟩
  · intro F
    rw [tensor_left,hp.unit,one_mul]
  · intro G
    rw [tensor_right,ht.unit,one_mul]

/-- After matching labels the first coordinate is the new uniform law.
For the second, follow the original shared extension, which already
has the correct product distribution. -/
private theorem updated {d k : ℕ} {x : ℤ} {J : Form Pair}
    {L : Form ((Pair × Word) × Word)} (hj : Joint k x J)
    (hl : Couples (sample k d) (space (k+d)) (proposal J d) (tree (k+d) x) L) :
    Joint (k+d) x (Finite.image L keep) := by
  refine ⟨?_, hl.right, ?_⟩
  · intro F hf
    apply hl.pos
    rintro ⟨p,w⟩ ⟨hp,hw⟩
    exact hf _ ⟨hw,append_mem hp.1.2 hp.2⟩
  · intro G
    exact (hl.left (fun p => G (shared p).2)).trans (proposal_right hj d G)

/-- Induct on the number of whole blocks after r. The joint law is
chosen before v. This order matters for bounds on moments and for
the limiting infinite-path argument. -/
theorem grid_joint {d : ℕ} (hd : 0 < d) {B c : ℝ} (hB : 0 < B)
    (hb : GridBound d B c) {r : ℕ} (hr : r < d) (n : ℕ) (x : ℤ) (hx : ¬3 ∣ x) :
    ∃ J : Form Pair, Joint (r+n*d) x J ∧ ∀ v : ℕ, d ≤ v →
      J (gridEvent d (r+n*d) v) ≤ bill d B c (r+n*d) v := by
  induction n with
  | zero =>
    rw [zero_mul,add_zero]
    refine ⟨_,initial_joint r x hx,?_⟩
    intro v hv
    -- The entire initial prefix is shorter than d. For every allowed threshold
    -- its bad event is empty under any pairing.
    have hz : gridEvent d r v = 0 := funext (impossible d (hr.le.trans hv))
    rw [hz,map_zero]
    exact bill_nonneg d hB _ _ _
  | succ n ih =>
    rw [Nat.succ_mul, ← add_assoc]
    let k := r+n*d
    obtain ⟨J,hj,h⟩ := ih
    -- Construct the adjusted law before introducing v. The estimate from
    -- matching is valid for every pair of event tests to which it is applied.
    obtain ⟨L,hl,hm⟩ := adjust hb hx hj
    refine ⟨_, updated hj hl, ?_⟩
    intro v hv
    by_cases hlate : v < k+d
    · let F := fun p : Pair × Word => gridEvent d k v p.1
      let H := fun z : (Pair × Word) × Word => gridEvent d (k+d) v (keep z)
      -- On matched histories the new indicator is at most the old one. All
      -- unmatched mass is charged at the current cut, without conditioning on
      -- earlier success.
      have ht := hm F H
        (by intro p _; unfold F gridEvent; split <;> norm_num)
        (by intro p _ w _; unfold H gridEvent; split <;> norm_num)
        (fun p hp w _ he => preserve v p hp w he)
      have he : proposal J d F = J (gridEvent d k v) := by
        unfold proposal F
        rw [tensor_left,(trials_law _).unit,one_mul]
      rw [he] at ht
      exact ht.trans ((add_le_add_left (h v hv) _).trans (bill_step hd hB c k v hlate))
    · have hz : gridEvent d (k+d) v = 0 := funext (impossible d (not_lt.mp hlate))
      change Finite.image L keep (gridEvent d (k+d) v) ≤ _
      rw [hz,map_zero]
      exact bill_nonneg d hB _ _ _

/-- Convert the late-cut sum to a bound at the requested threshold u.
The slack of two blocks covers the new block and the excursion inside
one block. One quarter of the original exponent suffices. -/
theorem bill_tail (d : ℕ) {B c : ℝ} (hB : 0 < B) (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ k u, bill d B c k (u-d) ≤ A * rate (c/4) u := by
  let H := Real.exp (c * Real.log (2+((2*d:ℕ):ℝ))^2)
  have hp : 0 < H := Real.exp_pos _
  have hs := rate_sum (show 0 < c/4 by positivity)
  have ht := hs.tsum_pos (fun i => (rate_pos _ i).le) 0 (rate_pos _ _)
  refine ⟨B * H * ∑' i, rate (c/4) i,by positivity,?_⟩
  intro k u
  have hu := rate_pos (c/4) u
  -- A nonzero summand must be late enough to exceed the threshold even after the
  -- within-block loss. Split its decay between that threshold and a summable
  -- factor in i.
  have term (i : ℕ) : (if u-d < i+d then B * rate c i else 0) ≤
      B * H * rate (c/4) u * rate (c/4) i := by
    have hi := rate_pos (c/4) i
    split
    next hv =>
      have he : rate (c/2) (2*d+i) = rate (c/4) (2*d+i) * rate (c/4) (2*d+i) := by
        unfold rate
        rw [← Real.exp_add]
        congr 1
        ring
      have hh := rate_shift hc (2*d) i (2*d) le_rfl
      rw [he] at hh
      have hj := rate_pos (c/4) (2*d+i)
      refine (mul_le_mul_of_nonneg_left hh hB.le).trans ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul (rate_mono (by positivity) (by omega))
          (rate_mono (by positivity) (by omega)) hj.le hu.le) hp.le) hB.le
    next => positivity
  refine (sum_le_sum (s:=range k) (fun i _ => term i)).trans ?_
  rw [← mul_sum, mul_right_comm _ (∑' i, rate (c/4) i)]
  exact mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum _ (fun i _ => (rate_pos _ _).le)) (by positivity)

/-- The extra grid estimate controls the *last* block with unequal
increments. At thresholds u ≥ 2d it holds at the earlier cut u−d, so
it controls excursions within blocks as well. This is the finite bound
used to pass to an infinite coupling in the paper. -/
theorem late_agreement :
    let d := (2:ℕ)^60
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x →
      ∃ J : Form Pair, Joint k x J ∧ ∀ u : ℕ,
        J (event k u) ≤ C * rate c u ∧
        (2*d ≤ u → J (gridEvent d k (u-d)) ≤ C * rate c u) := by
  let d := (2:ℕ)^60
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨B,c,hB,hc,h⟩ := grid_bound
  obtain ⟨A,ha,ht⟩ := bill_tail d hB hc
  have hp := rate_pos (c/4) (2*d)
  refine ⟨max A (rate (c/4) (2*d))⁻¹, c/4,by positivity,by positivity,?_⟩
  intro k x hx
  -- Every depth has exactly one such decomposition. It determines the grid and
  -- the joint measure independently of any threshold.
  obtain ⟨J,hj,he⟩ := grid_joint hd hB h (Nat.mod_lt k hd) (k/d) x hx
  rw [Nat.mul_comm (k/d) d, Nat.mod_add_div] at hj he
  refine ⟨J,hj,?_⟩
  intro u
  by_cases hu : 2*d ≤ u
  · have hb := (he (u-d) (by omega)).trans ((ht k u).trans
      (mul_le_mul_of_nonneg_right (le_max_left A (rate (c/4) (2*d))⁻¹) (rate_pos _ _).le))
    exact ⟨(hj.pos.mono (inside_block hd (by omega))).trans hb, fun _ => hb⟩
  · -- At small thresholds probability one is sufficient.
    refine ⟨?_,fun h => False.elim (hu h)⟩
    have h₁ : J (event k u) ≤ J 1 := hj.pos.mono fun p _ => by
      simp only [event,Pi.one_apply]; split <;> norm_num
    have h₂ : J 1 = 1 := (hj.right 1).trans (trials_law k).unit
    rw [h₂] at h₁
    exact h₁.trans ((inv_mul_cancel₀ hp.ne').symm.trans_le
      (mul_le_mul (le_max_right _ _) (rate_mono (by positivity) (by omega))
        hp.le (ha.le.trans (le_max_left _ _))))

/-- The finite path coupling theorem. A single distribution on pairs
of words has the two specified marginals and the bound for all integer
thresholds. For a real threshold take its floor and decrease the rate.
The first coordinate is recorded from the root toward the leaf. -/
theorem coupling :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x →
      ∃ J : Form Pair, Joint k x J ∧ ∀ u : ℕ, J (event k u) ≤ C * rate c u := by
  obtain ⟨C,c,hC,hc,h⟩ := late_agreement
  refine ⟨C,c,hC,hc,?_⟩
  intro k x hx
  obtain ⟨J,hj,he⟩ := h k x hx
  exact ⟨J,hj,fun u => (he u).1⟩

end Collatz.Profile
