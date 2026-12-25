import Profile.Conditioned
import Profile.Table

/-!
# The two uniform marginals at a prescribed total

At the last cut the completion weight is zero for a wrong total
and constant otherwise. Cancelling the binomial mass in the first
law leaves the reciprocal of the number of eligible legal words.
For the trial word the product probability cancels, leaving the
reciprocal of a binomial coefficient.

We expose the resulting probability table directly. Its support
identifies the direction of the paths and the two conditioning
events without any implicit probabilistic conventions.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile.Given
open MathFind.Bridge MathFind.Signed ApplegateLagarias Finset
open scoped Classical

variable {k m : ℕ} {c : ℝ} {x : ℤ}

/-- At a point mass one may compute the multiplier at the named word.
All other test values are zero, including words of the wrong length. -/
private theorem last_point (k m : ℕ) (u : Word) :
    mark k m k (point u) = fun v => (exactly m (u.count true) / chance k m) * point u v := by
  funext v
  by_cases h : v = u
  · subst v
    rw [mark,finish,bit_count]
  · simp [mark,point,h]

/-- Every surviving word in the chosen bin is equally probable. The
normalizer is a count of *words*, with a direct endpoint bijection
given separately in the forward-orbit file. -/
theorem first_atom (w : Safe c k m) (hx : ¬3 ∣ x) (u : Word) (hu : u.length = k) :
    firstLaw k m k x (point u) =
      if legal x u ∧ u.count true = m then
        (∑ z ∈ words k, if legal x z ∧ z.count true = m then (1:ℝ) else 0)⁻¹ else 0 := by
  have hp := chance_pos (feasible w.horizon w.small)
  have hn : (countStar k x : ℝ) ≠ 0 := by
    -- Positive occupancy also rules out an empty underlying level.
    have hi := w.occupied x hx
    rw [bin_words k x hx] at hi
    intro hz
    rw [hz,div_zero] at hi
    exact (lt_irrefl _ hi)
  change tree k x (mark k m k (point u)) / ratio k m k x = _
  rw [last_point,Finite.scalar,tree_atom _ hx _ hu,ratio_last,
    div_mul_eq_mul_div,div_div_div_cancel_right₀ hp.ne',bin_words k x hx]
  by_cases hl : legal x u
  · by_cases hm : u.count true = m
    · rw [ite_eq_left hl,ite_eq_left (And.intro hl hm),exactly,ite_eq_left hm,
        one_mul,inv_div_left,div_mul_cancel₀ _ hn]
    · simp [exactly,hm]
  · simp [hl]

/-- The two counts partition a word. We need the number of zeros
as well as the specified number of ones to cancel the product law. -/
private theorem both (u : Word) : u.count false + u.count true = u.length := by
  induction u with
  | nil => rfl
  | cons a u ih => cases a <;> simp <;> omega

/-- All ordinary binary words of the prescribed weight are equally
likely. The binomial coefficient occurs without a parity factor. -/
theorem second_atom (w : Safe c k m) (u : Word) (hu : u.length = k) :
    secondLaw k m k (point u) =
      if u.count true = m then (k.choose m : ℝ)⁻¹ else 0 := by
  change trials k (mark k m k (point u)) / 1 = _
  rw [last_point,Finite.scalar,trials_atom _ hu,div_one]
  by_cases hm : u.count true = m
  · have hz : u.count false = k-m := by have := both u; omega
    rw [exactly,ite_eq_left hm,ite_eq_left hm,hz,hm,binomial]
    have hn : (k.choose m : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (feasible w.horizon w.small)).ne'
    field_simp
  · simp [exactly,hm]

end Collatz.Profile.Given

namespace Collatz.Profile
open MathFind.Bridge MathFind.Signed Finset Filter Real Given
open scoped Classical

/-- The conditioned path theorem with its actual marginals and a
single table for all real thresholds. The width and the common lower
cutoff on k are fixed before the root and the required total. -/
theorem conditional_table :
    ∃ γ C c : ℝ, 0 < γ ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ m : ℕ,
      |center k m| ≤ γ * √(k:ℝ) * log k → ∀ x : ℤ, ¬3 ∣ x →
      ∃ R : Word → Word → ℝ, (∀ u v, 0 ≤ R u v) ∧
        (∑ u ∈ words k, ∑ v ∈ words k, R u v) = 1 ∧
        (∀ u ∈ words k, (∑ v ∈ words k, R u v) =
          if legal x u ∧ u.count true = m then
            (∑ z ∈ words k, if legal x z ∧ z.count true = m then (1:ℝ) else 0)⁻¹ else 0) ∧
        (∀ v ∈ words k, (∑ u ∈ words k, R u v) =
          if v.count true = m then (k.choose m : ℝ)⁻¹ else 0) ∧
        ∀ a : ℝ, 0 ≤ a →
          (∑ u ∈ words k, ∑ v ∈ words k, if ∃ j ≤ k,
            a < |((u.take j).count true : ℝ) - ((v.take j).count true : ℝ)|
            then R u v else 0) ≤ C * exp (-c * log (2+a)^2) := by
  obtain ⟨A,B,c,p⟩ := inputs
  obtain ⟨C,hC,h⟩ := p.coupling
  have hc := p.positive
  refine ⟨radius c,C,c/4/4/4,radius_pos hc,hC,by positivity,?_⟩
  filter_upwards [p.safe] with k hk
  intro m hm x hx
  have w := hk m hm
  obtain ⟨J,hj,he⟩ := h k m w x hx
  -- Apply exactly the same finite table conversion as in the
  -- unconditioned theorem. Only the two point masses have changed.
  obtain ⟨R,hR,ht,hl,hr,hu⟩ := as_table hC (by positivity) hj (w.laws le_rfl hx).2.unit he
  exact ⟨R,hR,ht,fun u hu => (hl u hu).trans (first_atom w hx u (words_mem.mp hu)),
    fun v hv => (hr v hv).trans (second_atom w v (words_mem.mp hv)),hu⟩

end Collatz.Profile
