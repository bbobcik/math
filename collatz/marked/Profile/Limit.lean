import Profile.Step

/-!
# The level size at every root

The constant test turns the one-tick histogram estimate into a
summable bound for the successive differences of the normalized sizes.
There is just one sequence in k, with no possible dependence on k
modulo the block length. Its limit f is defined on signed integers.

At level n the count uses only n+1 ternary digits. The approximation
at that level therefore gives a uniform modulus for f in the ternary
metric. This is the form of continuity used in the comparison with
residue-class averages.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open MathFind.Bridge ApplegateLagarias Filter
open scoped Topology

/-- Total mass of the pruned measure. Each legal leaf is paid q^k. -/
def total (k : ℕ) (x : ℤ) := hist k x (fun _ => 1)

/-- The profile at an integer. The use of `limUnder` here is a definition.
Existence and the quantitative bound are proved in `uniform_total`. -/
def profile (x : ℤ) := limUnder atTop (fun k => total k x)

/-- Passage to a constant test. A fresh independent trial preserves
total mass exactly, leaving only the summable error at each tick. -/
theorem total_step {B c : ℝ} (hb : OneStep B c) (k : ℕ) (x : ℤ) :
    |total (k+1) x - total k x| ≤ B * rate c k := by
  have he : next (fun _ => 1) = fun _ => 1 := by funext i; norm_num [next, q]
  simpa only [he,total] using hb k x (fun _ => 1) (by intro i; norm_num)

/-- A single approximation for all roots, including the zero measure
at nonunits. The approximation is to f(x) evaluated at the current root. -/
theorem uniform_total :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      (∀ x, Tendsto (fun k => total k x) atTop (𝓝 (profile x))) ∧
      ∀ k x, |total k x - profile x| ≤ B * rate c k := by
  -- For a constant test the Bernoulli operator acts as the identity. Thus
  -- single-step errors already control the telescoping tail of masses.
  obtain ⟨B,c,hB,hc,h⟩ := one_step
  obtain ⟨f,K,hK,hf,he⟩ := limit_of_steps total hB hc (total_step h)
  have heq : profile = f := funext fun x => (hf x).limUnder_eq
  rw [heq]
  exact ⟨K,c/2,hK,by positivity,hf,he⟩

/-- A usable pointwise form for taking limits in exact finite identities. -/
theorem total_limit (x : ℤ) : Tendsto (fun k => total k x) atTop (𝓝 (profile x)) := by
  obtain ⟨_,_,_,_,h,_⟩ := uniform_total
  exact h x

/-- Identify the normalized integer count, including earlier visits to
the root. The iterate at time k determines membership, with no condition
on the first hitting time. -/
theorem total_eq (k : ℕ) (x : ℤ) (hx : ¬3 ∣ x) :
    total k x = (3/4:ℝ)^k * (countStar k x : ℝ) :=
  pruned_count _ _ hx

/-- The C′ bounds pass to the limit at every unit root. The same
constants bound both the finite masses and the limits. -/
theorem profile_bounds :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ x : ℤ, ¬3 ∣ x →
      a ≤ profile x ∧ profile x ≤ A ∧ ∀ k, a ≤ total k x ∧ total k x ≤ A := by
  obtain ⟨a,A,ha,hA,h⟩ := mass_bounds
  refine ⟨a,A,ha,hA,?_⟩
  intro x hx
  exact ⟨ge_of_tendsto (total_limit x) (.of_forall fun k => (h k x hx).1),
    le_of_tendsto (total_limit x) (.of_forall fun k => (h k x hx).2), fun k => h k x hx⟩

/-- Main level-size theorem with no asymptotic abbreviations.
The positive constants are fixed before the depth and the integer. -/
theorem uniform_profile :
    ∃ a A B c : ℝ, 0 < a ∧ 0 < A ∧ 0 < B ∧ 0 < c ∧
    ∀ x : ℤ, ¬3 ∣ x → a ≤ profile x ∧ profile x ≤ A ∧
      ∀ k : ℕ, |(3/4:ℝ)^k * (countStar k x : ℝ) - profile x| ≤ B * rate c k := by
  obtain ⟨a,A,ha,hA,h⟩ := profile_bounds
  obtain ⟨B,c,hB,hc,_,hb⟩ := uniform_total
  refine ⟨a,A,B,c,ha,hA,hB,hc,?_⟩
  intro x hx
  refine ⟨(h x hx).1,(h x hx).2.1,fun k => ?_⟩
  rw [← total_eq k x hx]
  exact hb k x

/-- For clarity isolate the particular fixed integer left open by an
almost-everywhere statement on ternary units. -/
theorem root_one :
    0 < profile 1 ∧ Tendsto (fun k : ℕ => (3/4:ℝ)^k * (countStar k 1 : ℝ))
      atTop (𝓝 (profile 1)) := by
  obtain ⟨_,_,ha,_,hb⟩ := profile_bounds
  exact ⟨ha.trans_le (hb 1 (by decide)).1,
    (total_limit 1).congr' (.of_forall fun k => total_eq k 1 (by decide))⟩

/-- On one cylinder of n+1 digits the finite level n is constant.
Use it twice to control oscillation of the limiting profile there. -/
theorem trit_modulus :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ n : ℕ, ∀ x y : ℤ,
      ¬3 ∣ x → ¬3 ∣ y → (3:ℤ)^(n+1) ∣ y-x →
      |profile x - profile y| ≤ B * rate c n := by
  obtain ⟨B,c,hB,hc,_,h⟩ := uniform_total
  refine ⟨2*B,c,by positivity,hc,?_⟩
  intro n x y hx hy hd
  obtain ⟨u,hu⟩ := hd
  -- The two depth-n counts agree exactly. Only the two errors between a finite
  -- level and its own limit remain.
  have he : total n x = total n y := by
    rw [total_eq _ _ hx, total_eq _ _ hy, periodic_count n x u,
      show x + (3:ℤ)^(n+1)*u = y by linarith only [hu]]
  have ha := abs_le.mp (h n x)
  have hb := abs_le.mp (h n y)
  rw [he] at ha
  exact abs_le.mpr (by constructor <;> linarith)

/-- The one-step transfer equation follows by taking limits at the
actual children. It gives the probabilities for the infinite-path law. -/
theorem profile_equation (x : ℤ) :
    profile x = q * profile (2*x) +
      if x%9 = 2 ∨ x%9 = 8 then q * profile ((2*x-1)/3) else 0 := by
  -- Take the limit of the first-edge recursion. Both child roots stay fixed
  -- along the sequence of depths, including at the short cycle.
  have h := (total_limit x).comp (tendsto_add_atTop_nat 1)
  have he (k : ℕ) : total (k+1) x = q * total k (2*x) +
      if x%9 = 2 ∨ x%9 = 8 then q * total k ((2*x-1)/3) else 0 :=
    pruned_succ _ _ (fun _ => 1)
  apply tendsto_nhds_unique h
  simp only [Function.comp_def,he]
  split
  · exact ((total_limit _).const_mul q).add ((total_limit _).const_mul q)
  · simpa only [add_zero] using (total_limit (2*x)).const_mul q

end Collatz.Profile
