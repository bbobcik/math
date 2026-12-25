import Profile.Mode

/-!
# Sharp rate for total variation

Convolution with one new independent bit cannot increase the maximum
bin probability. Thus at an arbitrary depth the peak lies between
those for consecutive multiples of four. Multiplying by the depth
before comparing them costs at most four, since the peak is at most
one. The resulting bounded error is sufficient for an O(1/k) remainder
in total variation.

A forced first step supplies a fixed witness in each pair x, 2x
with x congruent to 1 modulo 3. All pairs share one depth threshold.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open Real

/-- All the mass functions used here are nonnegative, including at the
bins where a binomial coefficient outside its support evaluates to zero. -/
theorem top_nonneg (k : ℕ) : 0 ≤ topMass k := by
  rw [topMass,binomial]
  positivity

/-- Instead of separating the two possible modes, use the dual
description. Averaging the optimal sign for k+1 gives an admissible
test for k, and hence no larger value. -/
theorem top_antitone : Antitone topMass := by
  apply antitone_nat_of_succ_le
  intro k
  have he := diff_peak k _ (threshold_test ((k+1+1)/4)).next
  rw [smooth_next,threshold_value] at he
  unfold topMass
  linarith only [(le_abs_self _).trans he]

/-- At zero trials all probability lies at zero. -/
theorem top_le_one (k : ℕ) : topMass k ≤ 1 := by
  refine (top_antitone (Nat.zero_le k)).trans ?_
  norm_num [topMass,binomial]

/-- Scale by the depth before interpolation. At 4n the loss from the
Stirling ratio is at most the fixed leading coefficient, even for n=1. -/
theorem fourth (n : ℕ) :
    gaussian * √((4*n:ℕ):ℝ) - gaussian ≤ ((4*n:ℕ):ℝ) * topMass (4*n) ∧
    ((4*n:ℕ):ℝ) * topMass (4*n) ≤ gaussian * √((4*n:ℕ):ℝ) := by
  by_cases hn : n = 0
  · simp [hn,gaussian_pos.le]
  have hp : 0 < (n:ℝ) := by positivity
  have hu : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  -- At multiples of four the selected mode is exactly n. The only nonconstant
  -- factor left after scaling by the width is the Stirling ratio.
  have he : ((4*n:ℕ):ℝ) * topMass (4*n) =
      gaussian * √((4*n:ℕ):ℝ) * stirlingRatio n := by
    have hh := congrArg (fun z => √((4*n:ℕ):ℝ) * z) (central n (by omega))
    rw [← mul_assoc, ← sq, sq_sqrt (by positivity)] at hh
    rw [hh]
    ring
  obtain ⟨hl,hr⟩ := ratio_bounds n (by omega)
  have hs : √((4*n:ℕ):ℝ) ≤ 6*(n:ℝ) := by
    rw [sqrt_le_left (by positivity)]
    push_cast
    nlinarith
  have hq : √((4*n:ℕ):ℝ) * (1/(6*(n:ℝ))) ≤ 1 := by
    rw [← mul_div_assoc, mul_one,div_le_one (by positivity)]
    exact hs
  rw [he]
  have hg := gaussian_pos
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity))
    linarith only [mul_le_mul_of_nonneg_left hq hg.le]
  · exact mul_le_of_le_one_right (by positivity) hr

/-- Multiples of four on either side give a uniform error at every k.
The bound is intentionally loose. It yields the needed order without a
separate asymptotic calculation for each residue of k modulo four. -/
theorem gaussian_peak (k : ℕ) :
    |(k:ℝ)*topMass k - gaussian * √(k:ℝ)| ≤ 4 + gaussian := by
  let n := k/4
  let a := 4*n
  let b := 4*(n+1)
  have ha : a ≤ k := by unfold a n; omega
  have hb : k ≤ b := by unfold b n; omega
  have ha' : (k:ℝ) ≤ a + 4 := by exact_mod_cast (show k ≤ a+4 by unfold a n; omega)
  have hb' : (b:ℝ) ≤ k + 4 := by exact_mod_cast (show b ≤ k+4 by unfold b n; omega)
  -- Trap the unscaled peak between its values at adjacent multiples of four.
  -- Replacing the scaling factor k at either endpoint costs at most four.
  have hu := mul_le_mul ha' (top_antitone ha) (top_nonneg _) (by positivity)
  have hl := mul_le_mul hb' (top_antitone hb) (top_nonneg _) (by positivity)
  have hg := gaussian_pos
  have hr := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le (α:=ℝ) |>.mpr ha)) hg.le
  have hs := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le (α:=ℝ) |>.mpr hb)) hg.le
  have h₀ : (a:ℝ)*topMass a ≤ gaussian * √(a:ℝ) := (fourth n).2
  have h₁ : gaussian * √(b:ℝ) - gaussian ≤ (b:ℝ)*topMass b := (fourth (n+1)).1
  rw [abs_le]
  constructor <;> linarith only [hu,hl,hg,hr,hs,h₀,h₁,top_le_one a,top_le_one k]

/-- A scaled form of the sharp asymptotic with a uniform bounded error.
It is defined also at depth zero. -/
theorem scaled_variation :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x →
      |(k:ℝ)*tv k x - |correction x| * gaussian * √(k:ℝ)| ≤ C := by
  obtain ⟨B,hB,h⟩ := variation
  obtain ⟨H,hH,hh⟩ := correction_bound
  have hg := gaussian_pos
  refine ⟨B+H*(4+gaussian), by positivity, ?_⟩
  intro k x hx
  -- Multiplying by the depth turns the error C/(k+1) into a bounded error. This
  -- works even at k = 0.
  have ht : |(k:ℝ) * (tv k x - |correction x| * topMass k)| ≤ B := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (h k x hx) (Nat.cast_nonneg k)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have hp := mul_le_mul (hh x hx) (gaussian_peak k) (abs_nonneg _) hH.le
  rw [← abs_abs (correction x), ← abs_mul] at hp
  convert (abs_add_le _ _).trans (add_le_add ht hp) using 2
  ring

/-- The probability statement in the usual normalization, with
v = 3/16 and the constant fixed before k and the root. -/
theorem sharp_law :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k → ∀ x : ℤ, ¬3 ∣ x →
      |tv k x - |correction x| / √(2 * π * variance * (k:ℝ))| ≤ C / k := by
  obtain ⟨C,hC,h⟩ := scaled_variation
  refine ⟨C,hC,?_⟩
  intro k hk x hx
  have hp : 0 < (k:ℝ) := by positivity
  have hs : 0 < 2 * π * variance := by unfold variance; positivity
  rw [le_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, abs_of_pos hp]
  convert h k x hx using 2
  rw [sqrt_mul hs.le,gaussian]
  have he := sq_sqrt hp.le
  field_simp
  nlinarith [congrArg (fun z => |correction x| * z) he]

/-- A common cutoff for every pair. The witness y may depend on the pair
but cannot depend on k. This makes the lower bound a statement about one
fixed tree even when both members of the pair have a nonzero shift. -/
theorem sharp_pairs :
    ∃ N : ℕ, ∀ x : ℤ, x % 3 = 1 →
      ∃ y : ℤ, (y = x ∨ y = 2*x) ∧ 1/8 ≤ |correction y| ∧
        ∀ k : ℕ, N ≤ k → gaussian / 16 ≤ √(k:ℝ) * tv k y := by
  -- The remainder is uniform in the root. Make it smaller than half
  -- the guaranteed leading term before choosing any pair.
  obtain ⟨C,hC,h⟩ := scaled_variation
  have hp := gaussian_pos
  obtain ⟨N,hN⟩ := exists_nat_gt ((16*C/gaussian)^2)
  refine ⟨N,?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ : ∃ y : ℤ, (y = x ∨ y = 2*x) ∧ 1/8 ≤ |correction y| := by
    rcases pair_witness x hx with h|h
    · exact ⟨x, Or.inl rfl,h⟩
    · exact ⟨2*x, Or.inr rfl,h⟩
  refine ⟨y,hy,he,?_⟩
  intro k hk
  -- Compare after scaling by k. This avoids dividing by the square
  -- root of the depth until the cutoff has proved it is positive.
  have ht := hN.trans_le (Nat.cast_le.mpr hk)
  have hh : 16*C/gaussian < √(k:ℝ) := (Real.lt_sqrt (by positivity)).mpr ht
  have hs : 0 < √(k:ℝ) := lt_trans (by positivity) hh
  rw [div_lt_iff₀ hp] at hh
  have hl := (abs_le.mp (h k y (by omega))).1
  apply le_of_mul_le_mul_left _ hs
  rw [← mul_assoc _ _ (tv k y), ← sq, sq_sqrt (by positivity)]
  linarith only [hl,hh,mul_le_mul_of_nonneg_right he (mul_pos hp hs).le]

/-- The original pair on the short cycle. Specializing the uniform
result preserves the order of quantifiers in the earlier statement. -/
theorem sharp_witness :
    ∃ x : ℤ, (x = 1 ∨ x = 2) ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      gaussian / 16 ≤ √(k:ℝ) * tv k x := by
  obtain ⟨N,h⟩ := sharp_pairs
  obtain ⟨y,hy,_,he⟩ := h 1 (by decide)
  exact ⟨y,hy,N,he⟩

end Collatz.Profile
