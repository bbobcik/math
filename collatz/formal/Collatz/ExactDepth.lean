module

public import Collatz.OddCounts
public import Collatz.ObservedTotal
public import Collatz.PatternRoots

/-! The exact-depth statements use one density and one set of roots of
full measure. The population average, the exceptional set of roots and
the uniform bound for patterns have different quantifiers. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open MeasureTheory Filter Finset

/-- Write the error using the leaf counts of each weight. The last
digit of the root tests whether the last odd predecessor survives. -/
theorem joint_counts (k : ℕ) (f : TernaryUnit → ℝ) (x : TernaryUnit) :
    jointError k f x = ∑ j ∈ range (k+1),
      |(3/4:ℝ)^k * gaps k j (x.val (k+1)) - binomialQuarter k j * f x| := by
  unfold jointError
  simp_rw [marked_exact (le_refl (k+1))]

/-- The two exponents have different costs. Only the weight law needs
a root-dependent constant. All three estimates use the same density. -/
def DepthRates (a b : ℝ) : Prop :=
  ∃ f : TernaryUnit → ℝ, QuarterProfile f ∧
    (∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in atTop,
      (∫ x, |treeProfile k x - f x| ∂uniformUnits) ≤ D * (k:ℝ)^(-a)) ∧
    (∀ᶠ k : ℕ in atTop, (∫ x, jointError k f x ∂uniformUnits) ≤ (k:ℝ)^(-b)) ∧
    (∀ᵐ x ∂uniformUnits, 0 < f x ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      |treeProfile k x - f x| ≤ (11 * (64:ℝ)^a) * (k:ℝ)^(-a) ∧
      jointError k f x ≤ (k:ℝ)^(-b) ∧
      oddDistance k x ≤ C * (k:ℝ)^(-b))

/-- The digit decay input is used twice, first for unweighted depths
and then with a precision chosen to absorb the binomial shift. -/
theorem rates_of_decay {r a b : ℝ} (s : MarkScale r)
    (d : StationaryWords.Quarter.DigitDecay r) (cap : r ≤ 1)
    (ha : 0 < a) (la : a < r) (hb : 0 < b) (lb : s.w*b < s.v*r) :
    DepthRates a b := by
  obtain ⟨f,p,m,h⟩ := joint_limit_of_decay s (ha.trans la) cap d lb hb
  obtain ⟨g,q,_,D,pos,mean⟩ := depth_power_of_decay ha (la.le.trans cap) (d.weaken la.le)
  refine ⟨f,p,⟨D,pos,?_⟩,m,?_⟩
  · filter_upwards [mean] with k hk
    exact le_trans (integral_congr_ae ((p.unique q).mono fun x eq =>
      show |treeProfile k x - f x| = |treeProfile k x - g x| by rw [eq])).le hk
  · filter_upwards [p.positive, ae_depth_of_decay ha la (la.le.trans cap) d p,
      h, odd_power_of_joint p h] with x positive depth joint weight
    obtain ⟨C,hC,e⟩ := weight
    exact ⟨positive,C,hC,depth.and (joint.and e)⟩

/-- Unconditional range from the clocked grid proof. The group widths
10000 and 10106 balance the two errors exactly. -/
theorem grid_depth_rates {a b : ℝ} (ha : 0 < a) (la : a < 53/10000)
    (hb : 0 < b) (lb : b < 53/10106) : DepthRates a b := by
  let s : MarkScale (53/10000) := ⟨10000,10106,by decide,by decide,by norm_num⟩
  apply rates_of_decay s StationaryWords.Quarter.grid_decay (by norm_num) ha la hb
  norm_num [s]
  linarith

/-- Conditional transfer of the observed-total estimate of Garcia-Labiad,
Lemma 3.1. Digit i here is digit h = i+1 there. The hypothesis concerns
the mean conditional chi-square divergence from the uniform trit law. -/
theorem observed_total_rates
    (digit : ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop,
      StationaryWords.Quarter.observedChi h ≤ C * (h:ℝ)^(-(27/25:ℝ)))
    {a b : ℝ} (ha : 0 < a) (la : a < 1/25) (hb : 0 < b) (lb : b < 1/27) :
    DepthRates a b := by
  let s : MarkScale (1/25) := ⟨25,27,by decide,by decide,by norm_num⟩
  have d := StationaryWords.Quarter.decay_of_observed digit
  apply rates_of_decay s d (by norm_num) ha la hb
  norm_num [s]
  linarith

/-- At almost every fixed root all three bounds hold at every sufficiently
large depth. Only the last estimate needs division by the limiting size.
The two mean estimates use the same density as the pointwise statements. -/
theorem exact_depth :
    ∃ f : TernaryUnit → ℝ, QuarterProfile f ∧ DepthMean f ∧
      (∀ᶠ k : ℕ in atTop, (∫ x, jointError k f x ∂uniformUnits) ≤ (k:ℝ)^(-(1/191:ℝ))) ∧
      (∀ᵐ x ∂uniformUnits, 0 < f x ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
        |treeProfile k x - f x| ≤ (11 * (64:ℝ)^(1/189:ℝ)) * (k:ℝ)^(-(1/189:ℝ)) ∧
        jointError k f x ≤ (k:ℝ)^(-(1/191:ℝ)) ∧
        oddDistance k x ≤ C * (k:ℝ)^(-(1/191:ℝ))) :=
  grid_depth_rates (a := 1/189) (b := 1/191) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end Collatz.InverseTree
