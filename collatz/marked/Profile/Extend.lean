import Profile.Draw

/-!
# A block of successive paired draws

Advance the old pair one bit at a time. For a test of the first word,
the probability of an extension of length b is its independent trial
probability times the new completion factor, divided by the normalization
at the old cut. For a test of the second word we simply recover the next
prefix of the prescribed-total trial law.

This argument uses the one-coordinate marginals of each draw. We will
separately use their common ordering to track the count discrepancies.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile.Given
open MathFind.Bridge Collatz.Profile.Finite

/-- Apply d paired draws starting at t. Each new denominator counts
the available positions at the time of that draw. -/
def extend (k m t : ℕ) (J : Form Pair) : ℕ → Form Pair
  | 0 => J
  | d+1 => advance k m (t+d) (extend k m t J d)

variable {k m t d : ℕ} {x : ℤ} {J : Form Pair}

/-- Both coordinates of the proposal have length t+d. -/
theorem extend_on (h : JointAt k m t x J) (d : ℕ) :
    On (space (t+d) ×ˢ space (t+d)) (extend k m t J d) := by
  induction d with
  | zero => exact h.pos
  | succ d ih =>
    rw [extend,← add_assoc]
    exact advance_on ih _ _

/-- The probability of either new bit on its own depends only on
the corresponding prefix, even if the two histories differ. -/
theorem advance_marginals (k m t : ℕ) (J : Form Pair) (F : Word → ℝ) :
    advance k m t J (fun p => F p.1) = J (fun p => pull k m t F p.1) ∧
    advance k m t J (fun p => F p.2) = J (fun p => pull k m t F p.2) := by
  constructor
  · apply congrArg J
    funext p
    exact (paired_marginals _ _ (fun b => F (p.1++[b]))).1
  · apply congrArg J
    funext p
    exact (paired_marginals _ _ (fun b => F (p.2++[b]))).2

/-- Combine an ordinary final draw with the preceding fresh suffix.
The concatenations here append on the right, in inverse time order. -/
theorem fresh_succ (d : ℕ) (F : Word → ℝ) : fresh d (fresh 1 F) = fresh (d+1) F := by
  funext u
  unfold fresh
  rw [avg_cat]
  simp only [List.append_assoc]

/-- Pull a conditioned draw into the proposal. The new weight
cancels the old one before the independent suffixes are combined. -/
theorem proposed_succ (ht : t+d < k) (m : ℕ) (x : ℤ) (F : Word → ℝ) :
    proposed k m t d x (pull k m (t+d) F) = proposed k m t (d+1) x F := by
  rw [proposed,proposed,pull_mark ht,fresh_succ,← add_assoc]

/-- On the second side independent bits already start at the origin,
so the same operation gives the longer prefix law directly. -/
theorem second_succ (ht : t < k) (m : ℕ) (F : Word → ℝ) :
    secondLaw k m t (pull k m t F) = secondLaw k m (t+1) F := by
  change avg t (mark k m t _) / 1 = avg (t+1) (mark k m (t+1) F) / 1
  rw [pull_mark ht,avg_cat]
  rfl

/-- The first coordinate still needs its adjustment. The second has
already reached the correct conditional law. The two identities hold
under the very same joint extension. -/
theorem extend_marginals (h : JointAt k m t x J) (ht : t+d ≤ k) (F : Word → ℝ) :
    extend k m t J d (fun p => F p.1) = proposed k m t d x F ∧
    extend k m t J d (fun p => F p.2) = secondLaw k m (t+d) F := by
  induction d generalizing F with
  | zero =>
    have he (G : Word → ℝ) : fresh 0 G = G := by funext u; simp [fresh,avg]
    rw [extend,proposed,he]
    exact ⟨h.left F,h.right F⟩
  | succ d ih =>
    rw [extend,← add_assoc]
    have h₀ : t+d < k := by omega
    obtain ⟨hl,hr⟩ := advance_marginals k m (t+d) (extend k m t J d) F
    obtain ⟨h₁,h₂⟩ := ih h₀.le (pull k m (t+d) F)
    exact ⟨hl.trans (h₁.trans (proposed_succ h₀ m x F)),
      hr.trans (h₂.trans (second_succ h₀ m F))⟩

/-- Use the second marginal to read the total mass of the extension. -/
theorem extend_law {c : ℝ} (w : Safe c k m) (hx : ¬3 ∣ x) (h : JointAt k m t x J)
    (ht : t+d ≤ k) : Law (space (t+d) ×ˢ space (t+d)) (extend k m t J d) :=
  ⟨extend_on h d, (extend_marginals h ht 1).2.trans (w.laws ht hx).2.unit⟩

end Collatz.Profile.Given
