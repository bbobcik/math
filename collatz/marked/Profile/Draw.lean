import Profile.Hybrid

/-!
# Drawing the next two bits without increasing the discrepancy

For a prefix with i ones the next success probability is (m−i)/(k−t).
This is decreasing in i. A common uniform draw therefore gives a one
on both sides, a zero on both sides, or a one on the side behind.
The absolute difference of the counts cannot increase.

For impossible prefixes the likelihood ratio is zero. Clipping the
formula to [0,1] defines a probability there too. This makes the
monotonicity valid everywhere and leaves every expectation unchanged.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile.Given
open MathFind.Bridge Collatz.Profile.Finite

/-- Success probability for the next conditioned trial. Subtraction is
in the reals, including on the two infeasible sides of the interval. -/
def draw (k m t i : ℕ) : ℝ := min 1 (max 0 (((m:ℝ)-i) / ((k:ℝ)-t)))

/-- The probability convention at impossible prefixes is explicit. -/
theorem draw_bounds (k m t i : ℕ) : 0 ≤ draw k m t i ∧ draw k m t i ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

/-- The prefix with more successes has fewer left to draw. -/
theorem draw_mono {t k : ℕ} (ht : t < k) (m : ℕ) :
    Antitone (draw k m t) := by
  intro i j hij
  have hp : (0:ℝ) < k-t := sub_pos.mpr (by exact_mod_cast ht)
  unfold draw
  gcongr

/-- Undo the weighting for each next bit separately. Even at an
infeasible prefix both child weights are zero, so clipping is harmless. -/
theorem draw_weights {t k : ℕ} (ht : t < k) (m i : ℕ) :
    weight k m t i * draw k m t i = 1/4 * weight k m (t+1) (i+1) ∧
    weight k m t i * (1-draw k m t i) = q * weight k m (t+1) i := by
  have h := success ht m i
  have e := congrFun (backward ht m) i
  rw [next] at e
  suffices weight k m t i * draw k m t i = 1/4 * weight k m (t+1) (i+1) from
    ⟨this,by linarith only [this,e]⟩
  rw [h]
  rcases (weight_bounds k m t i).1.eq_or_lt with hz|hp
  · rw [← hz,zero_mul,mul_zero]
  · have hl : 0 ≤ ((m:ℝ)-i) / ((k:ℝ)-t) := by
      apply nonneg_of_mul_nonneg_left _ hp
      rw [← h]
      exact mul_nonneg (by norm_num) (weight_bounds _ _ _ _).1
    have hu : ((m:ℝ)-i) / ((k:ℝ)-t) ≤ 1 := by
      apply le_of_mul_le_mul_right _ hp
      rw [← h,one_mul]
      have hq := mul_nonneg (by norm_num [q] : 0 ≤ q) (weight_bounds k m (t+1) i).1
      linarith only [e,hq]
    rw [draw,max_eq_right hl,min_eq_right hu,mul_comm]

/-- Pull a test back across one conditional draw appended at the right. -/
def pull (k m t : ℕ) (F : Word → ℝ) (u : Word) : ℝ :=
  (1-draw k m t (ones u)) * F (u++[false]) + draw k m t (ones u) * F (u++[true])

/-- After multiplying by the old completion factor, the draw is
exactly an ordinary trial with the new completion factor. This is the
cancellation that preserves both marginals through a full block. -/
theorem pull_mark {k t : ℕ} (ht : t < k) (m : ℕ) (F : Word → ℝ) :
    mark k m t (pull k m t F) = fresh 1 (mark k m (t+1) F) := by
  funext u
  obtain ⟨h₁,h₀⟩ := draw_weights ht m (ones u)
  rw [mark,pull,mul_add,← mul_assoc,← mul_assoc,h₀,h₁]
  simp only [fresh,avg,mark,ones_append,ones,add_zero,q]
  ring

/-- Finite version of a common uniform draw with thresholds a and b.
The test arguments are the two new bits. In each branch exactly one
of the two off-diagonal outcomes has been omitted. -/
def paired (a b : ℝ) (F : Bool → Bool → ℝ) : ℝ :=
  if a ≤ b then (1-b) * F false false + (b-a) * F false true + a * F true true
  else (1-a) * F false false + (a-b) * F true false + b * F true true

/-- A test of only one new bit has its designated probability,
independently of the threshold used for the other bit. -/
theorem paired_marginals (a b : ℝ) (F : Bool → ℝ) :
    paired a b (fun x _ => F x) = (1-a)*F false + a*F true ∧
    paired a b (fun _ y => F y) = (1-b)*F false + b*F true := by
  unfold paired
  split <;> constructor <;> ring

/-- Apply the paired draw to a current pair of words, then append the
bits to the respective words and test the new pair. -/
def tickPair (k m t : ℕ) (F : Pair → ℝ) (p : Pair) : ℝ :=
  paired (draw k m t (ones p.1)) (draw k m t (ones p.2))
    (fun x y => F (p.1++[x], p.2++[y]))

/-- Integrating the tick against a joint law gives a linear expectation
again. Retaining full words allows later matching on their grid histories. -/
def advance (k m t : ℕ) (J : Form Pair) : Form Pair where
  toFun F := J (tickPair k m t F)
  map_add' F G := by
    have e : tickPair k m t (F+G) = tickPair k m t F + tickPair k m t G := by
      funext p
      simp only [tickPair,paired,Pi.add_apply]
      split <;> ring
    rw [e,map_add]
  map_smul' a F := by
    have e : tickPair k m t (a • F) = a • tickPair k m t F := by
      funext p
      simp only [tickPair,paired,Pi.smul_apply,smul_eq_mul]
      split <;> ring
    rw [e,map_smul]
    rfl

/-- Every sample gains one bit on both sides. Positivity includes
support, since the incoming and outgoing laws act on arbitrary tests. -/
theorem advance_on {t : ℕ} {J : Form Pair} (h : On (space t ×ˢ space t) J) (k m : ℕ) :
    On (space (t+1) ×ˢ space (t+1)) (advance k m t J) := by
  intro F hF
  apply h
  intro p hp
  have hu (x y : Bool) : 0 ≤ F (p.1++[x],p.2++[y]) :=
    hF _ ⟨append_mem hp.1 (show [x] ∈ space 1 from rfl),
      append_mem hp.2 (show [y] ∈ space 1 from rfl)⟩
  have ha := draw_bounds k m t (ones p.1)
  have hb := draw_bounds k m t (ones p.2)
  unfold tickPair paired
  split
  next he =>
    exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hb.2) (hu _ _))
      (mul_nonneg (sub_nonneg.mpr he) (hu _ _))) (mul_nonneg ha.1 (hu _ _))
  next he =>
    exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (hu _ _))
      (mul_nonneg (sub_nonneg.mpr (not_le.mp he).le) (hu _ _))) (mul_nonneg hb.1 (hu _ _))

end Collatz.Profile.Given
