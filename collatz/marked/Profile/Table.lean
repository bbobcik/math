import Profile.Atoms

/-!
# A literal probability table for the path theorem

Each row names a proposed inverse word and each column names a trial
word. The row sums are uniform on the legal paths and vanish elsewhere.
The column sums are the product probabilities of the independent bits.
The last inequality reads the maximum discrepancy over *all* times in
that very same table. Its threshold is an arbitrary nonnegative real.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open MathFind.Bridge MathFind.Signed ApplegateLagarias Finset Real
open scoped Classical

/-- Turn the expectation of a test of two words into a finite double sum. -/
theorem joint_sum {k : ℕ} {P Q : Finite.Form Word} {J : Finite.Form Pair}
    (hj : Finite.Couples (space k) (space k) P Q J) (F : Pair → ℝ) :
    J F = ∑ w ∈ words k, ∑ v ∈ words k, J (point (w,v)) * F (w,v) := by
  have hs : ∀ p ∈ space k ×ˢ space k, p ∈ words k ×ˢ words k :=
    fun _ h => mem_product.mpr ⟨words_mem.mpr h.1, words_mem.mpr h.2⟩
  rw [atomic hj.pos (words k ×ˢ words k) hs,sum_product]

/-- At each time the discrepancy is integral. Casting both counts
before subtracting preserves inequalities in both directions. -/
theorem real_cut (a b : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (a + ⌊u⌋₊ < b ∨ b + ⌊u⌋₊ < a) ↔ u < |(a:ℝ) - b| := by
  -- Strict exceedance of u by an integer equals strict
  -- exceedance of its floor, also when u itself is an integer.
  have h₀ := Nat.floor_le hu
  have h₁ := Nat.lt_floor_add_one u
  rw [lt_abs]
  constructor
  · rintro (h|h)
    · right
      have hh : (a:ℝ) + (⌊u⌋₊:ℝ) + 1 ≤ b := by exact_mod_cast h
      linarith
    · left
      have hh : (b:ℝ) + (⌊u⌋₊:ℝ) + 1 ≤ a := by exact_mod_cast h
      linarith
  · rintro (h|h)
    · right
      exact_mod_cast (show (b:ℝ) + (⌊u⌋₊:ℝ) < a by linarith)
    · left
      exact_mod_cast (show (a:ℝ) + (⌊u⌋₊:ℝ) < b by linarith)

/-- Rounding down the threshold loses at most a factor four in the
exponent constant. No separate small-u convention is needed. -/
theorem real_rate {u c : ℝ} (hu : 0 ≤ u) (hc : 0 < c) :
    rate c ⌊u⌋₊ ≤ exp (-(c/4)*log (2+u)^2) := by
  have ht := Nat.lt_floor_add_one u
  have hn := Nat.cast_nonneg (α:=ℝ) ⌊u⌋₊
  -- Rounding the threshold changes the logarithm by a bounded amount. The square
  -- comparison pays for it by reducing the exponent by a factor of four.
  have hl := log_le_log (by positivity : 0 < 2+u)
    (show 2+u ≤ (2+(⌊u⌋₊:ℝ))^2 by nlinarith)
  rw [log_pow] at hl
  norm_num at hl
  have h : log (2+u)^2 ≤ 4 * log (2+(⌊u⌋₊:ℝ))^2 := by
    nlinarith [log_nonneg (show 1 ≤ 2+u by linarith)]
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h hc.le])

/-- Convert a joint law into a table, leaving its marginal point
masses abstract. Both the free and the prescribed-total experiments
use the same conversion, including the rounding of the threshold. -/
theorem as_table {k : ℕ} {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    {P Q : Finite.Form Word} {J : Finite.Form Pair}
    (hj : Finite.Couples (space k) (space k) P Q J) (hQ : Q 1 = 1)
    (he : ∀ u : ℕ, J (event k u) ≤ C * rate c u) :
    ∃ R : Word → Word → ℝ, (∀ w v, 0 ≤ R w v) ∧
      (∑ w ∈ words k, ∑ v ∈ words k, R w v) = 1 ∧
      (∀ w ∈ words k, (∑ v ∈ words k, R w v) = P (point w)) ∧
      (∀ v ∈ words k, (∑ w ∈ words k, R w v) = Q (point v)) ∧
      ∀ u : ℝ, 0 ≤ u →
        (∑ w ∈ words k, ∑ v ∈ words k, if ∃ j ≤ k,
          u < |((w.take j).count true : ℝ) - ((v.take j).count true : ℝ)|
          then R w v else 0) ≤ C * exp (-(c/4) * log (2+u)^2) := by
  -- Use actual point masses as the entries. Testing with a function of one
  -- coordinate sums the table along the other coordinate.
  refine ⟨fun w v => J (point (w,v)), ?_, ?_, ?_, ?_, ?_⟩
  · intro w v
    exact hj.pos _ (by intro p _; unfold point; split <;> norm_num)
  · have hs := joint_sum hj 1
    simp only [Pi.one_apply,mul_one] at hs
    exact hs.symm.trans ((hj.right 1).trans hQ)
  · -- Select one first word and sum out the second. Interchanging
    -- the two finite sums puts the tested coordinate on the inside.
    intro w hw
    have hs := joint_sum hj (fun p => point w p.1)
    rw [hj.left] at hs
    simp only [point,mul_ite,mul_one,mul_zero] at hs
    rw [sum_comm] at hs
    simpa [point,hw] using hs.symm
  · intro v hv
    have hs := joint_sum hj (fun p => point v p.2)
    rw [hj.right] at hs
    simpa [point,mul_ite,hv] using hs.symm
  · intro u hu
    -- Only here, after the table is fixed, round the real threshold. Strict
    -- exceedance by an integer is unchanged by taking the floor.
    have ht := (he ⌊u⌋₊).trans (mul_le_mul_of_nonneg_left (real_rate hu hc) hC.le)
    rw [joint_sum hj] at ht
    simpa only [event,apart,real_cut _ _ hu,bit_count,mul_ite,mul_one,mul_zero] using ht

/-- An explicit finite joint distribution, stated without probability
library conventions. Its marginals and its running error refer to the
same table R. Entries outside the displayed finite square are unused. -/
theorem path_table :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x →
      ∃ R : Word → Word → ℝ, (∀ w v, 0 ≤ R w v) ∧
        (∑ w ∈ words k, ∑ v ∈ words k, R w v) = 1 ∧
        (∀ w ∈ words k, (∑ v ∈ words k, R w v) =
          if legal x w then (countStar k x : ℝ)⁻¹ else 0) ∧
        (∀ v ∈ words k, (∑ w ∈ words k, R w v) =
          (3/4:ℝ)^v.count false * (1/4:ℝ)^v.count true) ∧
        ∀ u : ℝ, 0 ≤ u →
          (∑ w ∈ words k, ∑ v ∈ words k, if ∃ j ≤ k,
            u < |((w.take j).count true : ℝ) - ((v.take j).count true : ℝ)|
            then R w v else 0) ≤ C * exp (-c * log (2+u)^2) := by
  obtain ⟨C,c,hC,hc,h⟩ := coupling
  refine ⟨C,c/4,hC,by positivity,?_⟩
  intro k x hx
  obtain ⟨J,hj,he⟩ := h k x hx
  obtain ⟨R,hR,hm,hl,hr,ht⟩ := as_table hC hc hj (trials_law _).unit he
  -- For a free endpoint no conditioning factors enter either row or column.
  exact ⟨R,hR,hm,fun w hw => (hl w hw).trans (tree_atom x hx w (words_mem.mp hw)),
    fun v hv => (hr v hv).trans (trials_atom v (words_mem.mp hv)),ht⟩

end Collatz.Profile
