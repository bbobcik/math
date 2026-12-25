import Profile
import Lean.Util.CollectAxioms

/-!
# Consumer checks for the uniform limits paper

Import exactly the reader's library. The definitions and proofs in this
file are downstream tests. No library theorem can use them.

1. State the level theorem with the shortcut written out, checking every
   vertex of the forward orbit. State the two extremal limits with a
   separate depth and ternary precision. Match the continuous extension
   and its integrals with the actual group and its reduction maps.
2. Count the odd inputs of *starting integers* and compare the resulting
   histogram to the factorial formula. Fix both the factor 1/2 in total
   variation and the sign of the translated mass.
3. Check the relative estimate on forward integers. Check both marginals
   of a single table before varying the threshold, in both experiments.
4. On infinite streams verify one probability measure for all prefixes
   and times. Read each block by counting its bits directly.
5. Exercise a few conventions at the first possible exceptional values.
6. Reject unexpected transitive axioms throughout the local library.
-/
set_option autoImplicit false
noncomputable section
namespace UniformChecks
open ApplegateLagarias Collatz.Profile MathFind.Signed Finset Filter Real
open Ternary.Critical (W Target)
open scoped Classical Topology

/-- Literal shortcut map. Odd inputs already include one halving. -/
def tick (z : ℤ) := if Even z then z/2 else (3*z+1)/2

/-- Count a starting integer once even when some vertices coincide.
There are k input parities, but k+1 vertices to test for pruning. -/
def size (k : ℕ) (x : ℤ) :=
  {z : ℤ | tick^[k] z = x ∧ ∀ j ≤ k, ¬3 ∣ tick^[j] z}.ncard

/-- All four constants precede both the root and the depth. The bound
permits x to change with k. Only the comparison profile is fixed. -/
theorem levels :
    ∃ a A B c : ℝ, 0 < a ∧ 0 < A ∧ 0 < B ∧ 0 < c ∧
    ∀ x : ℤ, ¬3 ∣ x → a ≤ profile x ∧ profile x ≤ A ∧
      ∀ k : ℕ, |(3/4:ℝ)^k * (size k x : ℝ) - profile x| ≤
        B * exp (-c * (log (2 + (k:ℝ)))^2) := by
  obtain ⟨a,A,B,c,ha,hA,hB,hc,h⟩ := uniform_profile
  refine ⟨a,A,B,c,ha,hA,hB,hc,?_⟩
  intro x hx
  obtain ⟨hl,hu,he⟩ := h x hx
  refine ⟨hl,hu,?_⟩
  intro k
  rw [show size k x = countStar k x from (countStar_pruned k x).symm]
  exact he k

/-- Agreement in n+1 ternary digits is tested on signed representatives.
Each bound has its own constants. The modulus may use depth n because
the last digit is consumed by pruning, even when n is zero. -/
theorem oscillation :
    ∀ g ∈ [profile, correction], ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ n : ℕ, ∀ x y : ℤ, ¬3 ∣ x → ¬3 ∣ y → (3:ℤ)^(n+1) ∣ y-x →
      |g x - g y| ≤ B * exp (-c * (log (2 + (n:ℝ)))^2) := by
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl
  · exact trit_modulus
  · exact correction_modulus

/-- State the first-edge equation with an explicit pruning test.
In particular residue five, though it permits division, has no odd
child in the pruned tree. Both surviving branches pay 3/4. -/
theorem recursion (x : ℤ) :
    profile x = 3/4 * profile (2*x) +
      if x%9 = 2 ∨ x%9 = 8 then 3/4 * profile ((2*x-1)/3) else 0 :=
  profile_equation x

/-- The start 2^k reaches 1 for the first time at k, even when k=0.
Spell out both the witness and the population so that a convention
excluding time zero or counting earlier visits would be visible. -/
theorem first_population (k : ℕ) :
    let starts := {z : ℤ | tick^[k] z = 1 ∧ ¬3 ∣ z ∧ ∀ j < k, tick^[j] z ≠ 1}
    (2:ℤ)^k ∈ starts ∧ 0 < starts.ncard :=
  ⟨power_visit k, hits_pos k⟩

/-- This limit averages over the 3^(k−n) lifts with n+1 fixed trits.
It is a limit in k for *fixed* n. -/
theorem cylinders (n : ℕ) (x : Target) :
    Tendsto (fun k : ℕ => (3/4:ℝ)^k *
      (∑ i ∈ range (3^(k-n)), (size k (x.val+i*3^(n+1)) : ℝ)) / (3:ℝ)^(k-n))
      atTop (𝓝 (W n x)) := by
  have he (k : ℕ) (y : ℤ) : size k y = countStar k y := (countStar_pruned k y).symm
  simp_rw [he]
  exact class_limit n x

/-- The two pairs of ordinary limits have the same endpoints. In
particular, changing precision cannot silently replace changing depth. -/
theorem extremes :
    let sizes := fun k => {m | ∃ x : ℤ, ¬3 ∣ x ∧ size k x = m}
    let f := Set.range (fun x : Target => profile x.val)
    Tendsto (fun k : ℕ => (3/4:ℝ)^k * ((sInf (sizes k) : ℕ) : ℝ)) atTop (𝓝 (sInf f)) ∧
    Tendsto (fun n => sInf (Set.range (W n))) atTop (𝓝 (sInf f)) ∧
    Tendsto (fun k : ℕ => (3/4:ℝ)^k * ((sSup (sizes k) : ℕ) : ℝ)) atTop (𝓝 (sSup f)) ∧
    Tendsto (fun n => sSup (Set.range (W n))) atTop (𝓝 (sSup f)) := by
  have he (k : ℕ) (y : ℤ) : size k y = countStar k y := (countStar_pruned k y).symm
  simp_rw [he]
  exact extremal_limit

section TernaryUnits
open MeasureTheory

/-- Use the 3-adic group and its ordinary Borel sets. The integral is
for probability Haar measure on the units. The two functions used in
the distribution results are exactly the indicated restrictions. -/
theorem profiles :
    IsProbabilityMeasure unitHaar ∧ unitHaar.IsHaarMeasure ∧
    ∃ f h : ℤ_[3]ˣ → ℝ, Continuous f ∧ Continuous h ∧
      (∀ x : Target, f (embed x) = profile x.val ∧ h (embed x) = correction x.val) ∧
      (∀ u, 0 < f u) ∧
      IsLeast (Set.range f) (sInf values) ∧ IsGreatest (Set.range f) (sSup values) ∧
      (∫ u, f u ∂unitHaar) = 1 ∧
      ∀ n : ℕ, ∀ x : Target,
        (∫ u in {u : ℤ_[3]ˣ | PadicInt.toZModPow (n+1) u.val = (x.val : ZMod _)},
          f u ∂unitHaar) = W n x / (2 * (3:ℝ)^n) := by
  obtain ⟨hf,hh,hx⟩ := continuous_profiles
  refine ⟨inferInstance,inferInstance,density,meanBias,hf,hh,hx,?_,
    attained.1,attained.2,normalized_density,?_⟩
  · intro u
    exact separated.1.trans_le (attained.1.2 ⟨u,rfl⟩)
  · intro n x
    change (∫ u in cylinder n x, density u ∂unitHaar) = _
    rw [class_integral,class_measure]
    ring

end TernaryUnits

/-- The numerator uses exactly the times 0 through k−1. A forward
start that reaches the root early still contributes its full k ticks. -/
def observed (k : ℕ) (x : ℤ) (i : ℕ) : ℝ :=
  ({z : ℤ | tick^[k] z = x ∧ ¬3 ∣ z ∧
    (∑ j ∈ range k, if tick^[j] z % 2 = 1 then 1 else 0) = i}.ncard : ℝ) /
    (size k x : ℝ)

/-- The binomial coefficient is zero at i > k. This matters at k+1. -/
def expected (k i : ℕ) : ℝ := (k.choose i : ℝ) * (1/4:ℝ)^i * (3/4:ℝ)^(k-i)

/-- Translate a bin through the proved path-to-integer bijection. -/
theorem read_bin (k : ℕ) (x : ℤ) (hx : ¬3 ∣ x) (m : ℕ) :
    observed k x m = bin k x m := by
  rw [observed, show size k x = countStar k x from (countStar_pruned k x).symm]
  exact (bin_forward k x hx m).symm

/-- The translated comparison vanishes on the left boundary. At k+1
the preceding mass is still present. Neither convention uses wraparound. -/
def translated (k i : ℕ) := if i = 0 then 0 else expected k (i-1)

/-- Sum over the extended support. The signed difference is previous
minus current, so a positive correction increases the mean. -/
theorem signed_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x →
      ((k:ℝ)+1) * (∑ i ∈ range (k+2), |observed k x i -
        (expected k i + correction x * (translated k i - expected k i))|) ≤ C := by
  have ht (k i : ℕ) : translated k i = previous k i := by
    cases i <;> simp [translated,expected,previous,binomial]
  obtain ⟨C,hC,h⟩ := sum_law
  refine ⟨C,hC,?_⟩
  intro k x hx
  simp_rw [read_bin k x hx, ht, show expected k = chance k from
    funext fun i => (binomial k i).symm]
  exact h k x hx

/-- In the local comparison there is no restriction on the bin. In
particular adding the k+1 term does not require extending the observed
law by any nonzero mass. -/
theorem single_bin :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x → ∀ i : ℕ,
      ((k:ℝ)+1) * √((k:ℝ)+1) * |observed k x i -
        (expected k i + correction x * (translated k i - expected k i))| ≤ C := by
  have ht (k i : ℕ) : translated k i = previous k i := by
    cases i <;> simp [translated,expected,previous,binomial]
  obtain ⟨C,hC,h⟩ := local_law
  refine ⟨C,hC,?_⟩
  intro k x hx i
  rw [read_bin k x hx, ht, show expected k i = chance k i from (binomial k i).symm]
  exact h k x hx i

/-- Compute the mean from the actual forward histogram. This is the
same signed shift as in both corrected approximations. -/
theorem mean :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x →
      |(∑ i ∈ range (k+1), (i:ℝ) * observed k x i) - (k:ℝ)/4 - correction x| ≤
        B * exp (-c * (log (2 + (k:ℝ)))^2) := by
  obtain ⟨B,c,hB,hc,h⟩ := uniform_shift
  refine ⟨B,c,hB,hc,?_⟩
  intro k x hx
  simp_rw [read_bin k x hx]
  rw [← uniform_sum k x (fun i => (i:ℝ)) _ (by omega), mean_eq k x hx, add_sub_cancel_left]
  exact h k x hx

/-- The original comparison involves two probability laws on 0,...,k.
Its leading coefficient uses v = 3/16, with k strictly positive. -/
theorem sharp :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k → ∀ x : ℤ, ¬3 ∣ x →
      |(∑ i ∈ range (k+1), |observed k x i - expected k i|) / 2 -
        |correction x| / √(2 * π * (3/16) * (k:ℝ))| ≤ C / k := by
  obtain ⟨C,hC,h⟩ := sharp_law
  refine ⟨C,hC,?_⟩
  intro k hk x hx
  simp_rw [read_bin k x hx, show expected k = chance k from
    funext fun i => (binomial k i).symm]
  exact h k hk x hx

/-- One cutoff for all pairs, then one fixed root per pair. The average
is over the actual forward preimages. Writing out total variation here
checks the factor of two in the lower bound as well as in the asymptotic. -/
theorem paired :
    ∃ N : ℕ, ∀ x : ℤ, x % 3 = 1 →
      correction (2*x) - correction x = 1/4 ∧
      ∃ y : ℤ, (y = x ∨ y = 2*x) ∧ 1/8 ≤ |correction y| ∧
        ∀ k : ℕ, N ≤ k → (1 / √(2 * π * (3/16))) / 16 ≤
          √(k:ℝ) * ((∑ i ∈ range (k+1), |observed k y i - expected k i|) / 2) := by
  obtain ⟨N,h⟩ := sharp_pairs
  refine ⟨N,?_⟩
  intro x hx
  obtain ⟨y,hy,hw,he⟩ := h x hx
  refine ⟨(doubling_pair x hx).2,y,hy,hw,?_⟩
  intro k hk
  have hu : ¬3 ∣ y := by omega
  simp_rw [read_bin k y hu, show expected k = chance k from
    funext fun i => (binomial k i).symm]
  exact he k hk

/-- Unnormalized mass of one bin as a weighted integer count. -/
def observedMass (k : ℕ) (x : ℤ) (i : ℕ) : ℝ :=
  (3/4:ℝ)^k * ({z : ℤ | tick^[k] z = x ∧ ¬3 ∣ z ∧
    (∑ j ∈ range k, if tick^[j] z % 2 = 1 then 1 else 0) = i}.ncard : ℝ)

/-- No factor of the number of leaves survives in the unnormalized
measure. The count is positive at the level even if this bin is empty. -/
theorem mass_bin (k : ℕ) (x : ℤ) (hx : ¬3 ∣ x) (i : ℕ) :
    observedMass k x i = total k x * bin k x i := by
  have hn : (countStar k x : ℝ) ≠ 0 := by
    have hp := total_pos k x hx
    rw [total_eq k x hx] at hp
    intro he
    rw [he,mul_zero] at hp
    exact (lt_irrefl _ hp)
  rw [total_eq _ _ hx,bin_forward _ _ hx]
  change _ = _ * (countStar k x : ℝ) * (_ / (countStar k x : ℝ))
  rw [mul_assoc,mul_div_cancel₀ _ hn]
  rfl

/-- Coefficients of P(z)^k (z−1)^j in the ordinary monomial basis.
Subtraction of the value at bin zero has no term on its left. -/
def translatedOrder (k : ℕ) : ℕ → ℕ → ℝ
  | 0, i => expected k i
  | j+1, 0 => -translatedOrder k j 0
  | j+1, i+1 => translatedOrder k j i - translatedOrder k j (i+1)

/-- This separate recurrence starts at the factorial formula. -/
theorem translation (k j i : ℕ) : translatedOrder k j i = differenceMass k j i := by
  induction j generalizing i with
  | zero => exact (binomial _ _).symm
  | succ j ih => cases i <;> simp only [translatedOrder,differenceMass,ih]

/-- At fixed order the signed polynomial can have nonzero
coefficients all the way through k+s. The sum reads each of them. -/
def error (s k : ℕ) (x : ℤ) (i : ℕ) :=
  observedMass k x i - ∑ j ∈ range (s+1), coefficient j x * translatedOrder k j i

/-- Both estimates use the same coefficient family for every s. -/
theorem orders (s : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x →
      (√((k:ℝ)+1))^(s+1) * (∑ i ∈ range (k+s+1), |error s k x i|) ≤ C ∧
      ∀ i, (√((k:ℝ)+1))^(s+2) * |error s k x i| ≤ D := by
  obtain ⟨C,D,hC,hD,h⟩ := higher_law s
  refine ⟨C,D,hC,hD,?_⟩
  intro k x hx
  simp only [error,mass_bin k x hx,translation]
  exact h k x hx

/-- Read the variance around the actual finite mean. All observations
in the inner and outer sums come from the same forward level. -/
theorem variance_term :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x →
      |(∑ i ∈ range (k+1), ((i:ℝ) -
        ∑ j ∈ range (k+1), (j:ℝ) * observed k x j)^2 * observed k x i) -
          ((k:ℝ)*(3/16) + correction x + 2 * (coefficient 2 x / profile x) - correction x^2)| ≤
        B * exp (-c * (log (2 + (k:ℝ)))^2) := by
  obtain ⟨B,c,hB,hc,h⟩ := variance_law
  refine ⟨B,c,hB,hc,?_⟩
  intro k x hx
  have hv := h k x hx
  rw [countVariance,uniform_sum k x _ (k+1) (by omega)] at hv
  simp_rw [uniform_sum k x (fun j => (j:ℝ)) (k+1) (by omega)] at hv
  simp_rw [read_bin k x hx]
  exact hv

/-- Use the empirical forward count in both the relative error and
the positivity claim. One common depth cutoff covers all the integers
in the window at all roots. The denominator is the exact binomial mass. -/
theorem relative :
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ m : ℕ,
      |(m:ℝ) - (k:ℝ)/4| ≤ γ * √(k:ℝ) * log k → ∀ x : ℤ, ¬3 ∣ x →
      0 < expected k m ∧ 0 < observed k x m ∧
      |observed k x m / expected k m -
        (1 + correction x * (((m:ℝ) - (k:ℝ)/4) / ((k:ℝ) * (3/16))))| ≤
          C * (1/k + ((m:ℝ) - (k:ℝ)/4)^2/(k:ℝ)^2) := by
  obtain ⟨γ,C,hγ,hC,h⟩ := relative_law
  refine ⟨γ,C,hγ,hC,?_⟩
  filter_upwards [h] with k hk
  intro m hm x hx
  rw [read_bin k x hx,show expected k m = chance k m from (binomial k m).symm]
  exact hk m hm x hx

/-- A common probability table for *all* real thresholds. The trial
column is a product probability on words. A binomial total alone would
not guarantee independent increments. -/
theorem running :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k : ℕ, ∀ x : ℤ, ¬3 ∣ x →
      ∃ R : List Bool → List Bool → ℝ, (∀ w v, 0 ≤ R w v) ∧
        (∑ w ∈ words k, ∑ v ∈ words k, R w v) = 1 ∧
        (∀ w ∈ words k, (∑ v ∈ words k, R w v) =
          if legal x w then (size k x : ℝ)⁻¹ else 0) ∧
        (∀ v ∈ words k, (∑ w ∈ words k, R w v) =
          (3/4:ℝ)^v.count false * (1/4:ℝ)^v.count true) ∧
        ∀ u : ℝ, 0 ≤ u →
          (∑ w ∈ words k, ∑ v ∈ words k, if ∃ j ≤ k,
            u < |((w.take j).count true : ℝ) - ((v.take j).count true : ℝ)|
            then R w v else 0) ≤ C * exp (-c * log (2+u)^2) := by
  have he (k : ℕ) (y : ℤ) : size k y = countStar k y := (countStar_pruned k y).symm
  simp_rw [he]
  exact path_table

/-- With the total prescribed, the normalizing constant on the left
is the cardinality of an integer bin. On the right it is an ordinary
binomial coefficient. No degree of freedom in either marginal remains. -/
theorem fixed_total :
    ∃ γ C c : ℝ, 0 < γ ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ m : ℕ,
      |(m:ℝ) - (k:ℝ)/4| ≤ γ * √(k:ℝ) * log k → ∀ x : ℤ, ¬3 ∣ x →
      ∃ R : List Bool → List Bool → ℝ, (∀ u v, 0 ≤ R u v) ∧
        (∑ u ∈ words k, ∑ v ∈ words k, R u v) = 1 ∧
        (∀ u ∈ words k, (∑ v ∈ words k, R u v) =
          if legal x u ∧ u.count true = m then
            ({z : ℤ | tick^[k] z = x ∧ ¬3 ∣ z ∧
              (∑ j ∈ range k, if tick^[j] z % 2 = 1 then 1 else 0) = m}.ncard : ℝ)⁻¹ else 0) ∧
        (∀ v ∈ words k, (∑ u ∈ words k, R u v) =
          if v.count true = m then (k.choose m : ℝ)⁻¹ else 0) ∧
        ∀ a : ℝ, 0 ≤ a →
          (∑ u ∈ words k, ∑ v ∈ words k, if ∃ j ≤ k,
            a < |((u.take j).count true : ℝ) - ((v.take j).count true : ℝ)|
            then R u v else 0) ≤ C * exp (-c * log (2+a)^2) := by
  obtain ⟨γ,C,c,hγ,hC,hc,h⟩ := conditional_table
  refine ⟨γ,C,c,hγ,hC,hc,?_⟩
  filter_upwards [h] with k hk
  intro m hm x hx
  obtain ⟨R,hR,ht,hl,hr,hu⟩ := hk m hm x hx
  refine ⟨R,hR,ht,?_,hr,hu⟩
  intro u h
  have he := hl u h
  rw [sum_boole,← Set.ncard_coe_finset,← (bin_bijection k x m).ncard_eq] at he
  exact he

section Infinite
open MeasureTheory

/-- Count directly in the last d letters of a prefix of length j. This
definition uses no subtraction of counts and agrees with the increment
of the running count, even when the prefix is shorter than d. -/
def inBlock (d j : ℕ) (u : ℕ → Bool) : ℕ :=
  ((initial j u).drop (j-d)).count true

/-- Split the prefix before its last block. Its total is the sum
of the two counts, so the signed difference is exactly the latter. -/
theorem read_block (d j : ℕ) (u : ℕ → Bool) :
    (inBlock d j u : ℤ) = blockTotal d j u := by
  have h := congrArg (List.count true) (List.take_append_drop (j-d) (initial j u))
  rw [List.count_append,take_initial _ (Nat.sub_le _ _)] at h
  unfold inBlock blockTotal Collatz.Profile.running
  omega

/-- The path and trial marginals use all ordered prefix words. One
measure on the product of two sequence spaces must give them, the
unbounded-time error estimate and eventual block agreement. -/
theorem streams :
    let d := (2:ℕ)^60
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x : ℤ, ¬3 ∣ x →
      ∃ μ : Measure ((ℕ → Bool) × (ℕ → Bool)), IsProbabilityMeasure μ ∧
        (∀ w : List Bool, μ.real {a | initial w.length a.1 = w} =
          if legal x w then (3/4:ℝ)^w.length * profile (endpoint x w) / profile x else 0) ∧
        (∀ w : List Bool, μ.real {a | initial w.length a.2 = w} =
          (3/4:ℝ)^w.count false * (1/4:ℝ)^w.count true) ∧
        (∀ᵐ a ∂μ, ∀ j, legal x (initial j a.1)) ∧
        (∀ u : ℝ, 0 ≤ u → μ.real {a | ∃ j,
          u < |((initial j a.1).count true : ℝ) - (initial j a.2).count true|} ≤
          C * exp (-c * log (2+u)^2)) ∧
        (∀ᵐ a ∂μ, ∃ N : ℕ, ∀ j : ℕ, N < j → d ∣ j →
          inBlock d j a.1 = inBlock d j a.2) := by
  -- Keep the given probability measure fixed. Only the notation
  -- for counting within blocks changes in the following conversion.
  obtain ⟨C,c,hC,hc,h⟩ := infinite_coupling
  refine ⟨C,c,hC,hc,?_⟩
  intro x hx
  obtain ⟨μ,ha,hb,hl,he,hg⟩ := h x hx
  refine ⟨μ,by infer_instance,ha,hb,hl,?_,?_⟩
  · intro u hu
    rw [neg_mul]
    exact he u hu
  · filter_upwards [hg] with a ha
    obtain ⟨N,hN⟩ := ha
    refine ⟨N,fun j hj hd => ?_⟩
    have eq := hN j hj hd
    rw [← read_block, ← read_block] at eq
    exact_mod_cast eq

end Infinite

-- The two-tick cycle is read backwards from the target. An odd first
-- inverse is impossible at 1. At 5 it is integral, but its child 3 dies.
example : itinerary 2 1 = [false,true] := by norm_num [itinerary,oddBit,T,Int.even_iff]
example : legal 1 [false,true] ∧ ¬legal 1 [true] ∧ ¬legal 5 [true] := by
  norm_num [legal]

-- The fixed point −1 has an all-odd inverse path at every depth.
-- Nonunits have no legal empty path, so there is no spurious mass at 0.
example : legal (-1) [true,true] ∧ ¬legal 0 [] := by norm_num [legal]
example : itinerary 3 (-1) = [true,true,true] := by
  norm_num [itinerary,oddBit,T,Int.even_iff,Function.iterate_succ_apply']
example : translated 0 0 = 0 ∧ translated 0 1 = 1 ∧ expected 0 1 = 0 := by
  norm_num [translated,expected]

-- A positive first correction at 2 relative to 1 is forced by the first
-- doubling. This sign is sensitive to the order in the signed difference.
example : correction 2 - correction 1 = 1/4 := correction_gap

-- Show the precise types of the boundary, correction and
-- coupling results used outside the three headline statements.
#check root_one
#check diagonal
#check separated
#check first_fraction
#check first_ratio
#check cycle_correction
#check first_bin
#check first_mean
#check mean_eq
#check uniform_shift
#check local_law
#check sharp_witness
#check doubling_pair
#check first_equation
#check sharp_pairs
#check path_table
#check late_agreement
-- The order bounds have two different quantifier patterns. All
-- moments share one coupling, while each expansion order can have
-- its own error constants.
#check real_moments
#check basis_start
#check basis_step
#check first_coefficients
#check coefficient_limit
#check continuous_coefficient
#print axioms Collatz.Profile.real_moments
#print axioms Collatz.Profile.continuous_coefficient
#print axioms Collatz.Profile.late_agreement
#print axioms Collatz.Profile.moments
#print axioms Collatz.Profile.first_mean
-- Audit the reformulations as well. A hidden assumption in a
-- conversion between counts and probabilities would matter just
-- as much as an assumption in the original library theorem.
#print axioms levels
#print axioms oscillation
#print axioms recursion
#print axioms paired
#print axioms Collatz.Profile.first_equation
#print axioms first_population
#print axioms cylinders
#print axioms extremes
#print axioms profiles
#print axioms signed_sum
#print axioms single_bin
#print axioms mean
#print axioms sharp
#print axioms orders
#print axioms variance_term
#print axioms relative
#print axioms running
#print axioms fixed_total
#print axioms streams

-- Check the imported modules by origin rather than by a hand-maintained
-- list of theorem names. This also covers private lemmas, generated proofs
-- and future additions. collectAxioms follows the full dependency graph.
-- A root import removed by mistake must not make the entire audit vacuous.
run_cmd do
  let header := (← Lean.getEnv).header
  let mut checked : Nat := 0
  let mut modules : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if (`Profile).isPrefixOf mod || (`Marked).isPrefixOf mod then
      modules := modules + 1
      for decl in data.constNames do
        for ax in ← Lean.collectAxioms decl do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "unexpected axiom {ax} in {decl}"
        checked := checked + 1
  unless checked > 0 do throwError "no declarations from the local libraries"
  Lean.logInfo m!"Checked {checked} declarations from {modules} local modules"

end UniformChecks
