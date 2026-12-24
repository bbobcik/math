module

public import Collatz.MovingDepth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise convergence for ordinary pruned trees. The power saving in the
clock-conditioned signal has exponent 1.0106, allowing
removal of the logarithmic loss. The threshold may depend on the
chosen infinite ternary root. No particular integer root is asserted
to have the almost-everywhere property. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open MeasureTheory Real Filter Topology Finset
open scoped ENNReal

/-- All versions of the stationary probability density agree almost
everywhere with respect to uniform units. -/
theorem QuarterProfile.unique {f g : TernaryUnit → ℝ} (p : QuarterProfile f)
    (q : QuarterProfile g) : f =ᵐ[uniformUnits] g := by
  have eq := (withDensity_eq_iff_of_sigmaFinite p.1.ennreal_ofReal.aemeasurable
    q.1.ennreal_ofReal.aemeasurable).mp (p.2.2.2.symm.trans q.2.2.2)
  filter_upwards [eq,p.2.2.1,q.2.2.1] with x e a b
  exact (ENNReal.ofReal_eq_ofReal_iff a b).mp e

/-- The selected dyadic block index goes to infinity with the depth. -/
theorem block_index : Tendsto (fun k : ℕ => k.log2-5) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro n
  filter_upwards [eventually_ge_atTop (2^(n+5))] with k hk
  have pos : 0 < k := lt_of_lt_of_le (by positivity) hk
  have a := (Nat.le_log2 pos.ne').mpr hk
  omega

/-- At every large depth k, the logarithm selects exactly one of
the consecutive blocks used in the maximal estimate. -/
theorem block_size {k : ℕ} (h : 32 ≤ k) :
    2^(k.log2-5+5) ≤ k ∧ k < 2^(k.log2-5+6) := by
  have pos : k ≠ 0 := by omega
  have l := (Nat.le_log2 pos).mpr (show 2^5 ≤ k from h)
  rw [Nat.sub_add_cancel l,show k.log2-5+6 = k.log2+1 by omega]
  exact ⟨Nat.log2_self_le pos,Nat.lt_log2_self⟩

/-- Pointwise power rate. The constant here can even be chosen once.
Only the starting threshold changes with the root. -/
theorem ae_depth_of_decay {a b : ℝ} (ha : 0 < a) (lt : a < b) (le : a ≤ 1)
    (d : StationaryWords.Quarter.DigitDecay b) {f : TernaryUnit → ℝ} (p : QuarterProfile f) :
    ∀ᵐ x ∂uniformUnits, ∀ᶠ k : ℕ in atTop,
      |treeProfile k x - f x| ≤ (11 * (64:ℝ)^(a:ℝ)) * (k:ℝ)^(-(a:ℝ)) := by
  obtain ⟨g,q,h⟩ := ae_blocks ha lt le d
  filter_upwards [h,p.unique q] with x good e
  filter_upwards [block_index.eventually good,eventually_ge_atTop 32] with k hk big
  obtain ⟨lo,hi⟩ := block_size big
  rw [e,mul_assoc]
  apply (hk _ lo hi).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [pow_add,mul_comm] at hi
  unfold dyadicRate
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using cutoff_power
    (show 0 < k by omega) hi.le ha.le

/-- The unconditional pointwise rate. -/
theorem ae_depth_power {f : TernaryUnit → ℝ} (p : QuarterProfile f) :
    ∀ᵐ x ∂uniformUnits, ∀ᶠ k : ℕ in atTop,
      |treeProfile k x - f x| ≤ (11 * (64:ℝ)^(1/189:ℝ)) * (k:ℝ)^(-(1/189:ℝ)) :=
  ae_depth_of_decay (by norm_num) (by norm_num) (by norm_num) StationaryWords.Quarter.grid_decay p

/-- The weaker error bound follows with room to spare. -/
theorem depth_almost {f : TernaryUnit → ℝ} (p : QuarterProfile f) : DepthAlmost f := by
  filter_upwards [ae_depth_power p,p.positive] with x hx pos
  refine ⟨pos,11*(64:ℝ)^(1/189:ℝ),by positivity,?_⟩
  have big := tendsto_log_atTop.comp
    (tendsto_atTop_add_const_left atTop (2:ℝ) tendsto_natCast_atTop_atTop)
  filter_upwards [hx,big.eventually (eventually_ge_atTop 1)] with k b hk
  exact b.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk))

/-- The normalized counts converge to the density for almost every
fixed ternary root, along the full sequence of tick depths. -/
theorem depth_convergence {f : TernaryUnit → ℝ} (p : QuarterProfile f) :
    ∀ᵐ x ∂uniformUnits, Tendsto (fun k => treeProfile k x) atTop (𝓝 (f x)) := by
  have decay := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/189)).comp
    tendsto_natCast_atTop_atTop).const_mul (11 * (64:ℝ)^(1/189:ℝ))
  rw [mul_zero] at decay
  filter_upwards [ae_depth_power p] with x hx
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  filter_upwards [hx,decay.eventually_lt_const he] with k hk s
  rw [Real.dist_eq]
  exact hk.trans_lt s

/-- A positive convergent sequence with positive limit has a positive
lower bound and a finite upper bound over all indices. -/
theorem bounded_of_limit {b : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (pos : ∀ i, 0 < b i)
    (t : Tendsto b atTop (𝓝 a)) : ∃ c C : ℝ, 0 < c ∧ ∀ i, c ≤ b i ∧ b i ≤ C := by
  obtain ⟨N,h⟩ := eventually_atTop.mp ((t.eventually_const_lt (half_lt_self ha)).and
    (t.eventually_lt_const (show a < a+1 by linarith)))
  have ne : (range (N+1)).Nonempty := nonempty_range_iff.mpr (by omega)
  obtain ⟨i,_,lo⟩ := exists_min_image _ b ne
  obtain ⟨j,_,hi⟩ := exists_max_image _ b ne
  refine ⟨min (b i) (a/2),max (b j) (a+1),lt_min (pos _) (half_pos ha),?_⟩
  intro k
  rcases le_total N k with hn|hn
  · exact ⟨(min_le_right _ _).trans (h k hn).1.le,(h k hn).2.le.trans (le_max_right _ _)⟩
  have mem := mem_range.mpr (Nat.lt_succ_of_le hn)
  exact ⟨(min_le_left _ _).trans (lo k mem),(hi k mem).trans (le_max_left _ _)⟩

/-- At almost every fixed root, one pair of constants works at every
depth. Their dependence on the root distinguishes this from C#. -/
theorem root_bounds :
    ∀ᵐ x ∂uniformUnits, ∃ c C : ℝ, 0 < c ∧ ∀ k, c ≤ treeProfile k x ∧ treeProfile k x ≤ C := by
  obtain ⟨f,p,pos,_⟩ := positive_depth_mean
  filter_upwards [depth_convergence p,pos] with x t hp
  refine bounded_of_limit hp (fun k => ?_) t
  unfold treeProfile normalized
  exact mul_pos (by positivity) (Nat.cast_pos.mpr (positive _ _))

/-- The same integrable density works simultaneously for the mean
estimate and the fixed-root estimate. -/
theorem depth_limits :
    ∃ f : TernaryUnit → ℝ, QuarterProfile f ∧ DepthMean f ∧ DepthAlmost f ∧
      (∀ᵐ x ∂uniformUnits, 0 < f x ∧ Tendsto (fun k => treeProfile k x) atTop (𝓝 (f x))) := by
  obtain ⟨f,p,pos,b,_⟩ := positive_depth_mean
  exact ⟨f,p,b,depth_almost p,pos.and (depth_convergence p)⟩

/-- A fixed compatible root has probability zero. Even the whole
countable set of ordinary integer representatives is negligible. -/
instance : NullSingletonClass uniformUnits where
  measure_singleton x := by
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    apply le_antisymm _ measureReal_nonneg
    have grow : Tendsto (fun n : ℕ => unitScale (n+1)) atTop atTop := by
      simp only [scale_succ]
      exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3)).const_mul_atTop
        (by norm_num)
    have t : Tendsto (fun n : ℕ => 1/unitScale (n+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop grow
    apply ge_of_tendsto' t
    intro n
    have h := measureReal_mono (μ := uniformUnits)
      (show {x} ⊆ cell (n+1) (x.val (n+1)) from Set.singleton_subset_iff.mpr rfl)
    rw [measureReal_def (s := cell _ _),uniform_cell (by omega) (x.lt _) (x.unit n),
      ENNReal.toReal_ofReal (div_nonneg zero_le_one (scale_pos _).le)] at h
    exact h

/-- All eligible natural-number targets taken together have measure
zero, so the probabilistic limit cannot select any one of them. -/
theorem natural_roots_null :
    uniformUnits (Set.range (fun z : Root => TernaryUnit.ofNat z.val z.property)) = 0 :=
  (Set.countable_range _).measure_zero _

end Collatz.InverseTree
