import Profile.Trits
import Profile.Continuity

/-!
# Continuous extensions to all 3-adic units

The two integer functions f and h have the same kind of modulus in the
number of common trits. We extend each by evaluating it at successively
more precise integer representatives. The error on a *whole cylinder*
is uniform and can be compared with any integer in the cylinder.

At the end we match extrema. Compactness gives actual optimizers in
the completion. The integer range can have an unattained endpoint.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open Filter
open Ternary.Critical (Target W)
open scoped Topology

/-- A common format for the integer estimates in Limit and Continuity.
Only the values at integer units occur here. -/
def Modulus (g : ℤ → ℝ) : Prop :=
  ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ n : ℕ, ∀ x y : ℤ,
      ¬3 ∣ x → ¬3 ∣ y → (3:ℤ)^(n+1) ∣ y-x →
      |g x - g y| ≤ B * rate c n

/-- Read increasingly long prefixes of the 3-adic input. The limit
exists for functions satisfying Modulus, as proved below. -/
def onUnits (g : ℤ → ℝ) (u : Roots) : ℝ :=
  limUnder atTop (fun n => g (representative n u).val)

variable {g : ℤ → ℝ}

/-- The representatives can change at every precision. Their successive
function values still have a common summable bound on their differences. -/
theorem Modulus.converges (hg : Modulus g) (u : Roots) :
    Tendsto (fun n => g (representative n u).val) atTop (𝓝 (onUnits g u)) := by
  obtain ⟨B,c,hB,hc,h⟩ := hg
  let G := fun n v => g (representative n v).val
  have step (n v) : |G (n+1) v - G n v| ≤ B * rate c n := by
    rw [abs_sub_comm]
    exact h n _ _ (representative n v).property (representative (n+1) v).property
      (same_class (mem_representative n v) (Nat.le_succ n))
  obtain ⟨f,_,_,hf,_⟩ := limit_of_steps G hB hc step
  change Tendsto (fun n => G n u) atTop (𝓝 (limUnder atTop (fun n => G n u)))
  rw [(hf u).limUnder_eq]
  exact hf u

/-- Compare with an arbitrary center, even one that need not occur
in the selected sequence. Fix the precision *before* taking the limit. -/
theorem Modulus.on_cylinder (hg : Modulus g) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ n : ℕ, ∀ x : Target, ∀ u ∈ cylinder n x,
      |onUnits g u - g x.val| ≤ B * rate c n := by
  obtain ⟨B,c,hB,hc,h⟩ := hg
  refine ⟨B,c,hB,hc,?_⟩
  intro n x u hu
  apply le_of_tendsto (((Modulus.converges ⟨B,c,hB,hc,h⟩ u).sub_const (g x.val)).abs)
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [abs_sub_comm]
  exact h n _ _ x.property (representative m u).property (same_class hu hm)

/-- In particular the extension has exactly the original integer values. -/
theorem Modulus.at_integer (hg : Modulus g) (x : Target) :
    onUnits g (embed x) = g x.val := by
  obtain ⟨B,c,_,hc,h⟩ := hg.on_cylinder
  have hz : Tendsto (fun n => B * rate c n) atTop (𝓝 0) := by
    simpa using (rate_zero hc).const_mul B
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (ge_of_tendsto hz (.of_forall fun n => h n x (embed x) (digits_embed n x))))

/-- Uniform approximation by functions of finitely many trits implies
continuity. Each approximating function is constant on each of finitely
many open classes, regardless of how g behaves on the integers. -/
theorem Modulus.continuous (hg : Modulus g) : Continuous (onUnits g) := by
  obtain ⟨B,c,_,hc,h⟩ := hg.on_cylinder
  let G := fun n u => g (representative n u).val
  have hu : TendstoUniformly G (onUnits g) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hz : Tendsto (fun n => B * rate c n) atTop (𝓝 0) := by
      simpa using (rate_zero hc).const_mul B
    filter_upwards [hz.eventually (gt_mem_nhds hε)] with n hn
    intro u
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (h n _ u (mem_representative n u)) hn
  apply hu.continuous
  exact (Eventually.of_forall fun n =>
    ((digits_local n).comp (fun a => g a.val)).continuous).frequently

/-- The extension is continuous and its range is exactly the closure
of the range on integer units. There is no density or measure exception. -/
theorem Modulus.range_eq (hg : Modulus g) :
    Set.range (onUnits g) = closure (Set.range (fun x : Target => g x.val)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u,rfl⟩
    exact mem_closure_of_tendsto (hg.converges u)
      (.of_forall fun n => ⟨representative n u,rfl⟩)
  · apply closure_minimal _ (isCompact_range hg.continuous).isClosed
    rintro _ ⟨x,rfl⟩
    exact ⟨embed x,hg.at_integer x⟩

/-- The level profile f of the paper. -/
def density : Roots → ℝ := onUnits profile

/-- The signed mean correction h of the paper. -/
def meanBias : Roots → ℝ := onUnits correction

/-- Both extensions on one domain. Each agrees with the function in
the integer statements. In particular a nonzero bias at a specified
integer cannot disappear by passing to a different almost-everywhere version. -/
theorem continuous_profiles :
    Continuous density ∧ Continuous meanBias ∧
    ∀ x : Target, density (embed x) = profile x.val ∧ meanBias (embed x) = correction x.val :=
  ⟨Modulus.continuous trit_modulus,Modulus.continuous correction_modulus,
    fun x => ⟨Modulus.at_integer trit_modulus x,Modulus.at_integer correction_modulus x⟩⟩

/-- Completing the domain takes the closure of the range.
The infimum and supremum already identified by the two sequences of
extrema are the attained minimum and maximum on the compact group. -/
theorem attained :
    IsLeast (Set.range density) (sInf values) ∧ IsGreatest (Set.range density) (sSup values) := by
  have hs : Set.range density = closure values := Modulus.range_eq trit_modulus
  have hn : values.Nonempty := ⟨_,⟨⟨1,by decide⟩,rfl⟩⟩
  rw [hs]
  refine ⟨⟨csInf_mem_closure hn profile_range.1,?_⟩,
    ⟨csSup_mem_closure hn profile_range.2,?_⟩⟩
  · rw [lowerBounds_closure]
    exact (isGLB_csInf hn profile_range.1).1
  · rw [upperBounds_closure]
    exact (isLUB_csSup hn profile_range.2).1

/-- Every point of each cylinder is close to its class mean, uniformly
in its center. This error will be integrated on progressively finer
classes in order to recover an exact identity for the Haar integral. -/
theorem density_on_class :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ n : ℕ, ∀ x : Target, ∀ u ∈ cylinder n x,
      |density u - W n x| ≤ B * rate c n := by
  obtain ⟨B,c,hB,hc,h⟩ := Modulus.on_cylinder trit_modulus
  obtain ⟨A,r,hA,hr,w⟩ := uniform_classes
  refine ⟨B+A,min c r,by positivity,by positivity,?_⟩
  intro n x u hu
  refine (abs_sub_le _ (profile x.val) _).trans ?_
  rw [add_mul,abs_sub_comm (profile x.val)]
  exact add_le_add
    ((h n x u hu).trans (mul_le_mul_of_nonneg_left (weaken (min_le_left _ _) _) hB.le))
    ((w n x).trans (mul_le_mul_of_nonneg_left (weaken (min_le_right _ _) _) hA.le))

end Collatz.Profile
