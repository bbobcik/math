import Profile.CatchUp
import Profile.WeightedGrid
import Profile.Coupling

/-!
# A single coupling for all thresholds at a prescribed total

Each provisional extension has the correct conditional trial marginal.
We only need to change the tree coordinate. Couple the extended pair
to the new tree word, asking for agreement of the *whole history* of
tree counts on the grid. This costs a summable amount, uniformly in
the horizon, the root and the total in the central window.

On success the comparison at the preceding cuts survives, and the
new gap cannot exceed the previous final gap. On failure allow an
arbitrary change to the whole past. Only a failure later than the
threshold could give a discrepancy that exceeds it.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile.Given
open MathFind.Bridge Collatz.Profile.Finite
open scoped Classical

variable {d k m t : ℕ} {A B c : ℝ} {x : ℤ} {J : Form Pair}

/-- Keep the newly sampled tree word and the trial word of the
extension. The provisional tree word has served its purpose. -/
def keepWord (z : Pair × Word) : Pair := (z.2,z.1.2)

/-- The adjustment can replace the individual tree bits, but a
successful match leaves every observed discrepancy unchanged. -/
private theorem preserve (v : ℕ) (z : Pair) (w : Word) (he : Agree d k z.1 w) :
    cutEvent d k v (keepWord (z,w)) ≤ cutEvent d k v z := by
  unfold cutEvent
  split
  next h =>
    obtain ⟨j,hj,hdiv,ha⟩ := h
    suffices ∃ i ≤ k, d ∣ k-i ∧ apart z i v by rw [ite_eq_left this]
    refine ⟨j,hj,hdiv,?_⟩
    unfold apart
    rw [he j hj hdiv]
    exact ha
  next => split <;> norm_num

/-- Extend and then correct. The result is a joint law chosen
independently of v. In particular we may test all thresholds in the
same adjusted sample. -/
theorem Inputs.update (p : Inputs d A B c) (w : Safe c k m) (ht : t+d ≤ k)
    (hx : ¬3 ∣ x) (h : JointAt k m t x J) :
    ∃ J' : Form Pair, JointAt k m (t+d) x J' ∧ ∀ v,
      J' (cutEvent d (t+d) v) ≤ J (cutEvent d t v) + 4*B*price c d*rate (c/4) t := by
  let f := record d (t+d)
  -- A bounded test on labels is a grid test. Both denominators have
  -- already been handled in compare_grid, including the earlier one.
  have he (Z : (Fin (t+d+1) → Fin (t+d+1)) → ℝ) (hz : ∀ i, |Z i| ≤ (1:ℝ)) :
      |extend k m t J d (fun z => Z (f z.1)) - firstLaw k m (t+d) x (fun u => Z (f u))| ≤
        4*B*price c d*rate (c/4) t := by
    rw [(extend_marginals h ht (fun u => Z (f u))).1]
    exact p.compare_grid w ht hx
      ⟨fun _ _ => hz _,fun _ _ _ _ ha => congrArg Z (record_iff.mpr ha)⟩
  obtain ⟨L,hl,hm⟩ := match_labels (extend_law w hx h ht) (w.laws ht hx).1
    ((finite_space _).prod (finite_space _)) (finite_space _) (fun z => f z.1) f he
  refine ⟨Finite.image L keepWord,⟨?_,hl.right,?_⟩,?_⟩
  · intro F hf
    apply hl.pos
    rintro ⟨z,u⟩ ⟨hz,hu⟩
    exact hf _ ⟨hu,hz.2⟩
  · intro G
    -- The right marginal already had the required value. Reading
    -- the second word out of the larger sample keeps this identity.
    exact (hl.left (fun z => G z.2)).trans (extend_marginals h ht G).2
  · intro v
    have hu := hm (cutEvent d (t+d) v) (fun z => cutEvent d (t+d) v (keepWord z))
      (by intro z _; unfold cutEvent; split <;> norm_num)
      (by intro z _ u _; unfold cutEvent; split <;> norm_num)
      (fun z _ u _ e => preserve v z u (record_iff.mp e))
    exact hu.trans (add_le_add_left (extend_cuts h ht v) _)

/-- If the entire horizon is shorter than or equal to v, any two
words pass the test. No distributional information is needed. -/
private theorem early_cuts {v : ℕ} (d : ℕ) (hv : t ≤ v) : cutEvent d t v = 0 := by
  funext z
  apply ite_eq_right
  rintro ⟨j,hj,_,ha⟩
  have := prefix_le z.1 j
  have := prefix_le z.2 j
  unfold apart at ha
  omega

/-- Uniform control over the grid after n full extensions. The short
initial segment may be paired independently. The final horizon k and
the required total m are fixed throughout this induction. -/
theorem Inputs.grid_joint (p : Inputs d A B c) (w : Safe c k m) {r : ℕ} (hr : r < d)
    (n : ℕ) (ht : r+n*d ≤ k) (hx : ¬3 ∣ x) :
    ∃ J : Form Pair, JointAt k m (r+n*d) x J ∧ ∀ v : ℕ, d ≤ v →
      J (cutEvent d (r+n*d) v) ≤ bill d (4*B*price c d) (c/4) (r+n*d) v := by
  have hB := p.right
  have hp := price_pos c d
  have h₀ : 0 < 4*B*price c d := by positivity
  induction n with
  | zero =>
    rw [zero_mul,add_zero] at ht ⊢
    refine ⟨_,w.initial ht hx,?_⟩
    intro v hv
    rw [early_cuts d (hr.le.trans hv),map_zero]
    exact bill_nonneg d h₀ _ _ _
  | succ n ih =>
    rw [Nat.succ_mul,← add_assoc] at ht ⊢
    obtain ⟨J,hj,he⟩ := ih (by omega)
    obtain ⟨L,hl,hm⟩ := p.update w ht hx hj
    refine ⟨L,hl,?_⟩
    intro v hv
    by_cases hlate : v < r+n*d+d
    · exact (hm v).trans ((add_le_add_left (he v hv) _).trans
        (bill_step p.length h₀ _ _ _ hlate))
    · -- For a short horizon we do not charge even a failed match.
      rw [early_cuts d (not_lt.mp hlate),map_zero]
      exact bill_nonneg d h₀ _ _ _

/-- All times, in one joint law with the prescribed count. Passing
from the cut estimate to the full event costs at most d in the
threshold. The tail sum starts one more block earlier. -/
theorem Inputs.coupling (p : Inputs d A B c) :
    ∃ C : ℝ, 0 < C ∧ ∀ k m, Safe c k m → ∀ x : ℤ, ¬3 ∣ x →
      ∃ J : Form Pair, JointAt k m k x J ∧ ∀ u : ℕ,
        J (event k u) ≤ C * rate (c/4/4) u := by
  have hB := p.right
  have hp := price_pos c d
  have hc := p.positive
  obtain ⟨D,hD,ht⟩ := bill_tail d (by positivity : 0 < 4*B*price c d)
    (by positivity : 0 < c/4)
  have he := rate_pos (c/4/4) (2*d)
  refine ⟨max D (rate (c/4/4) (2*d))⁻¹,by positivity,?_⟩
  intro k m w x hx
  have hk : k%d + (k/d)*d = k := by rw [Nat.mul_comm (k/d) d,Nat.mod_add_div]
  obtain ⟨J,hj,hu⟩ := p.grid_joint w (Nat.mod_lt k p.length) (k/d) hk.le hx
  rw [hk] at hj hu
  refine ⟨J,hj,?_⟩
  intro u
  by_cases hv : 2*d ≤ u
  · exact (hj.pos.mono (inside_cuts p.length (by omega))).trans
      ((hu (u-d) (by omega)).trans ((ht k u).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (rate_pos _ _).le)))
  · -- The rate is bounded away from zero over this fixed initial
    -- interval. The unit mass of the second marginal is sufficient.
    have hi : J (event k u) ≤ J 1 := hj.pos.mono fun z _ => by
      simp only [event,Pi.one_apply]; split <;> norm_num
    have h₁ : J 1 = 1 := (hj.right 1).trans (w.laws le_rfl hx).2.unit
    rw [h₁] at hi
    exact hi.trans ((inv_mul_cancel₀ he.ne').symm.trans_le
      (mul_le_mul (le_max_right _ _) (rate_mono (by positivity) (by omega))
        he.le (hD.le.trans (le_max_left _ _))))

end Collatz.Profile.Given
