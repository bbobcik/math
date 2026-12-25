import Profile.Mean

/-!
# Ternary continuity of the correction

Each odd inverse can consume one ternary digit and the final unit test
can consume one more. At depth n, n+1 digits of the root therefore
determine the whole pruned word distribution. In particular we may
compare the two limiting shifts via a common finite experiment.

We state the resulting modulus on signed integer representatives.
It provides the unique continuous extension to ternary units by
completion and gives a uniform rate even at roots chosen with n.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open MathFind.Bridge

/-- At every finite depth even a test of the entire word is periodic.
The odd-child calculation uses exact division only in the two allowed
residue classes, so it remains valid at negative integers. -/
theorem pruned_periodic (n : ℕ) {x y : ℤ} (h : (3:ℤ)^(n+1) ∣ y-x) (Z : Word → ℝ) :
    pruned n x Z = pruned n y Z := by
  -- An odd edge consumes one ternary digit when we divide by three. Congruence
  -- at n+1 digits leaves the one digit needed to test the final unit.
  induction n generalizing x y Z with
  | zero =>
    rw [pow_one] at h
    simp only [pruned,paths,live]
    split_ifs <;> first | rfl | omega
  | succ n ih =>
    have h₉ : 9 ∣ y-x := dvd_trans (pow_dvd_pow (3:ℤ) (by omega : 2 ≤ n+1+1)) h
    have e : y%9 = x%9 := by omega
    have hd : (3:ℤ)^(n+1) ∣ 2*y-2*x := by
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (by omega : n+1 ≤ n+1+1)) h) _
    rw [pruned_succ, pruned_succ, e, ih hd]
    split
    next hx =>
      have ho : (3:ℤ)^(n+1) ∣ (2*y-1)/3 - (2*x-1)/3 := by
        apply Int.dvd_of_mul_dvd_mul_left (by decide : (3:ℤ) ≠ 0)
        rw [← pow_succ',show 3*((2*y-1)/3 - (2*x-1)/3) = 2*(y-x) by omega]
        exact dvd_mul_of_dvd_right h _
      rw [ih ho]
    next => rfl

/-- Taking the quotient preserves equality of the two finite means. -/
theorem shift_periodic (n : ℕ) {x y : ℤ} (h : (3:ℤ)^(n+1) ∣ y-x) :
    shift n x = shift n y := by
  unfold shift centered total hist
  rw [pruned_periodic n h, pruned_periodic n h (fun _ => 1)]

/-- The shift and the leading profile need not share numerical constants.
Both have logarithmic-square moduli in the number of common digits. -/
theorem correction_modulus :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ n : ℕ, ∀ x y : ℤ,
      ¬3 ∣ x → ¬3 ∣ y → (3:ℤ)^(n+1) ∣ y-x →
      |correction x - correction y| ≤ B * rate c n := by
  obtain ⟨B,c,hB,hc,h⟩ := uniform_shift
  refine ⟨2*B,c,by positivity,hc,?_⟩
  intro n x y hx hy hd
  -- Insert the two finite shifts at depth n. Periodicity makes their difference
  -- vanish, leaving two copies of the uniform tail.
  have ha := abs_le.mp (h n x hx)
  have hb := abs_le.mp (h n y hy)
  rw [shift_periodic n hd] at ha
  exact abs_le.mpr (by constructor <;> linarith)

end Collatz.Profile
