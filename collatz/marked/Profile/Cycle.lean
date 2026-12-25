import Profile.Visits
import Profile.Forward
import Profile.Bins

/-!
# What changes under a first-visit restriction?

There are two two-tick prefixes at 1. One returns to 1 with one odd
inverse. The other reaches 4 with none. This elementary split relates
the *centered* means at 1 and 4 without evaluating either limit.

The second prefix describes every first visit of length at least two.
Deleting it lowers the depth by two without changing the odd count.
The final estimate uses the actual forward first-visit set in its bins.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open ApplegateLagarias Filter Function Finset
open scoped Topology

/-- At time k the only possible states with T²(y)=1 are 1 and 4.
The first alternative is the whole earlier-visitor set. -/
theorem first_at_four (k : ℕ) :
    visits (k+2) = {z : ℤ | T^[k] z = 4 ∧ ¬3 ∣ z} := by
  have two (y : ℤ) : T^[2] y = 1 ↔ y = 1 ∨ y = 4 := by
    change T (T y) = 1 ↔ _
    simp only [T,Int.even_iff]
    split_ifs <;> omega
  rw [first_fiber]
  ext z
  simp only [Set.mem_sdiff,Set.mem_ofPred,show k+2 = 2+k by omega,iterate_add_apply,two]
  omega

/-- For a first visit of length at least two the last inputs are
4 and 2, both even. The odd target 1 is reached after the final input. -/
theorem first_odd {k : ℕ} {z : ℤ} (hz : z ∈ visits (k+2)) :
    oddInputs (k+2) z = oddInputs k z := by
  rw [first_at_four] at hz
  simp only [oddInputs,sum_range_succ,iterate_succ_apply' T k,hz.1]
  norm_num [T,Int.even_iff]

/-- At 1, every legal word of length at least two starts with 00 or 01.
The prefixes differ by exactly one odd tick. The two factors q
account for the normalized weight of each two-bit prefix. -/
theorem cycle_split (k : ℕ) (Z : ℕ → ℝ) :
    hist (k+2) 1 Z = q^2 * (hist k 4 Z + hist k 1 (fun i => Z (i+1))) := by
  rw [forced]
  unfold hist
  rw [pruned_succ,ite_eq_left (by decide : (2:ℤ)%9 = 2 ∨ (2:ℤ)%9 = 8)]
  rw [sq,mul_assoc,mul_add q (pruned k 4 _)]
  rfl

/-- At the limit the return branch has probability q² and the other
one has probability 1−q². Avoid ratios until taking the limit. -/
theorem cycle_mass : profile 4 = 7/9 * profile 1 := by
  have h := (total_limit 1).comp (tendsto_add_atTop_nat 2)
  have he : profile 1 = q^2 * (profile 4 + profile 1) := by
    apply tendsto_nhds_unique h
    convert ((total_limit 4).add (total_limit 1)).const_mul (q^2) using 1
    funext k
    exact cycle_split k (fun _ => 1)
  unfold q at he
  linarith

/-- Both branches lose half a unit to the two new ticks of centering.
The return branch also gains one success. -/
theorem cycle_centered (k : ℕ) :
    centered (k+2) 1 = q^2 *
      ((-(1/2) * total k 4 + centered k 4) + (1/2 * total k 1 + centered k 1)) := by
  have h₀ : center (k+2) = fun i => -(1/2) + 1 * center k i := by
    funext i
    unfold center
    push_cast
    ring
  have h₁ : (fun i => center (k+2) (i+1)) = fun i => 1/2 + 1 * center k i := by
    funext i
    unfold center
    push_cast
    ring
  rw [centered,cycle_split,h₁,h₀,hist_affine,hist_affine,one_mul,one_mul]

/-- Take the two branches to the limit before dividing by either mass.
The equation determines a difference even though the separate
values of the two corrections are left unspecified. -/
theorem cycle_correction : correction 1 - correction 4 = 1/7 := by
  obtain ⟨B,c,_,hc,hB⟩ := uniform_first
  have h (x : ℤ) : Tendsto (fun k => centered k x) atTop (𝓝 (first x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun k => (Real.dist_eq _ _).trans_le (hB k x)) (by simpa using (rate_zero hc).const_mul B)
  have he : first 1 = q^2 *
      ((-(1/2) * profile 4 + first 4) + (1/2 * profile 1 + first 1)) := by
    apply tendsto_nhds_unique ((h 1).comp (tendsto_add_atTop_nat 2))
    simp only [Function.comp_def,cycle_centered]
    exact ((((total_limit 4).const_mul (-(1/2))).add (h 4)).add
      (((total_limit 1).const_mul (1/2)).add (h 1))).const_mul (q^2)
  -- After the mass substitution the remaining relation is linear.
  rw [cycle_mass,q] at he
  have hp := profile_pos 1 (by decide)
  unfold correction
  rw [cycle_mass]
  field_simp
  linarith

/-- Probability of the m-th bin among pruned first visits to 1.
`hits_pos` covers every depth. Only the reduction to root 4 needs
two or more ticks, since it removes a specific two-bit prefix. -/
def firstBin (k m : ℕ) : ℝ :=
  ({z : ℤ | z ∈ visits k ∧ oddInputs k z = m}.ncard : ℝ) / hits k

/-- The entire first-visit histogram agrees with the shorter one at 4.
This also accounts for the two unattainable bins at the right boundary. -/
theorem first_bin (k m : ℕ) : firstBin (k+2) m = bin k 4 m := by
  have he : {z : ℤ | z ∈ visits (k+2) ∧ oddInputs (k+2) z = m} =
      {z : ℤ | T^[k] z = 4 ∧ ¬3 ∣ z ∧ oddInputs k z = m} := by
    ext z
    constructor
    · rintro ⟨hz,hm⟩
      rw [first_odd hz] at hm
      rw [first_at_four] at hz
      exact ⟨hz.1,hz.2,hm⟩
    · rintro ⟨ht,hu,hm⟩
      have hz : z ∈ visits (k+2) := by rw [first_at_four]; exact ⟨ht,hu⟩
      exact ⟨hz,(first_odd hz).trans hm⟩
  rw [firstBin,he,hits,first_at_four,bin_forward k 4 (by decide)]

/-- Express the mean at the *original* depth k+2. The loss of two
ticks gives −1/2. The change of root gives a further −1/7, hence −9/14. -/
theorem first_mean :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ k : ℕ,
      |(∑ m ∈ range (k+3), (m:ℝ) * firstBin (k+2) m) -
        (((k:ℝ)+2)/4 + correction 1 - 9/14)| ≤ B * rate c k := by
  obtain ⟨B,c,hB,hc,h⟩ := uniform_shift
  refine ⟨B,c,hB,hc,?_⟩
  intro k
  have he := uniform_sum k 4 (fun i => (i:ℝ)) (k+3) (by omega)
  simp_rw [first_bin]
  rw [← he,mean_eq k 4 (by decide)]
  convert h k 4 (by decide) using 2
  linarith [cycle_correction]

end Collatz.Profile
