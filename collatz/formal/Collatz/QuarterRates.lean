module

public import Collatz.SharpRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the already proved tree growth theorem
at depth 32n. This leaves an exponentially small projection error
on n trits, even compared with the worst normalized count. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Filter Real Topology

/-- All unit cylinders have the same exponential rate. The absolute
error is taken *after* dividing the logarithm by the precision. -/
def QuarterMassRate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ z : ℕ, z%3 ≠ 0 →
    0 < cylinderMass n z ∧ |log (cylinderMass n z) / n + log 3| ≤ ε

/-- Conjecture C gives arbitrarily small exponential bounds for
the normalized counts, uniformly in the chosen root. -/
theorem subexp_counts {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, BetweenUnits (exp (-δ*k)) (exp (δ*k)) (normalized k) := by
  have v := (Growth.rate_iff (f := fun k (z : Root) => leaves k z.val)
    (fun k z => positive k z.val) (log (4/3))).mpr conjectureC δ hd
  filter_upwards [v] with k hk z hz
  have e : (3/4:ℝ)^k = exp (-(log (4/3)*k)) := by
    rw [exp_neg,mul_comm,exp_natCast_mul,exp_log (by norm_num : (0:ℝ)<4/3),← inv_pow]
    norm_num
  have h := hk ⟨z,hz⟩
  unfold normalized
  rw [e]
  constructor
  · have a := mul_le_mul_of_nonneg_left h.1 (exp_pos (-(log (4/3)*k))).le
    rw [← exp_add,show -(log (4/3)*k) + (log (4/3)-δ)*k = -δ*k by ring] at a
    exact a
  have a := mul_le_mul_of_nonneg_left h.2 (exp_pos (-(log (4/3)*k))).le
  rw [← exp_add,show -(log (4/3)*k) + (log (4/3)+δ)*k = δ*k by ring] at a
  exact a

/-- A fixed linear depth makes the error at most a quarter per trit. -/
theorem projection_error (n z : ℕ) :
    |quotient (32*n) n z - residueDensity n z| ≤ (1/4:ℝ)^n := by
  apply (quotient_error _ _ _).trans
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

/-- Absorb the projection error while retaining explicit factors.
The lower bound is useful even for negative moments. -/
theorem quarter_densities {δ : ℝ} (hd : 0 < δ) (small : δ ≤ log 2) :
    ∀ᶠ n : ℕ in atTop, BetweenUnits (exp (-δ*n)/2) (2*exp (δ*n)) (residueDensity n) := by
  have growth : Tendsto (fun n : ℕ => 32*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 32*n by omega) tendsto_id
  filter_upwards [growth.eventually (subexp_counts (show 0 < δ/32 by positivity)),
    eventually_ge_atTop 1] with n hn one z hz
  have h := quotient_between hn n one z hz
  push_cast at h
  rw [show -(δ/32)*(32*n) = -δ*n by ring, show δ/32*(32*n) = δ*n by ring] at h
  have err := abs_le.mp (projection_error n z)
  have f : (1/4:ℝ)^n ≤ exp (-δ*n)/2 := by
    rw [show (1/4:ℝ) = (1/2) * (1/2) by norm_num,_root_.mul_pow,show exp (-δ*n)/2 = exp (-δ*n)*(1/2) by ring]
    apply mul_le_mul _ (pow_le_of_le_one (by norm_num) (by norm_num) (by omega))
      (by positivity) (by positivity)
    rw [mul_comm (-δ),exp_natCast_mul]
    apply pow_le_pow_left₀ (by norm_num)
    rw [exp_neg,← one_div (exp δ)]
    exact one_div_le_one_div_of_le (exp_pos _) ((exp_le_exp.mpr small).trans_eq
      (exp_log (by norm_num)))
  have g : exp (-δ*n) ≤ exp (δ*n) := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  constructor <;> linarith [exp_pos (δ*n)]

/-- Cylinder masses at p = 1/4 are uniformly 3^(−n+o(n)), even
if the residue is selected separately at each precision. -/
theorem quarter_mass_rate : QuarterMassRate := by
  intro ε he
  let δ := min (ε/2) (log 2)
  have hd : 0 < δ := lt_min (by positivity) (log_pos (by norm_num))
  have small : δ ≤ ε/2 := min_le_left _ _
  have unb := tendsto_natCast_atTop_atTop.const_mul_atTop (α := ℝ) (half_pos he)
  filter_upwards [quarter_densities hd (min_le_right _ _),eventually_gt_atTop 0,
    unb.eventually (eventually_ge_atTop (log 3))] with n hn pn large z hz
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr pn
  have d := hn z hz
  have m : 0 < cylinderMass n z := by
    have low : 0 < residueDensity n z := lt_of_lt_of_le (by positivity) d.1
    exact pos_of_mul_pos_right low (by positivity)
  have a : exp (-δ*n) ≤ 3^n * cylinderMass n z * 2 := by
    unfold residueDensity at d
    linarith [show 0 < (3:ℝ)^n * cylinderMass n z by positivity]
  have b : 3^n * cylinderMass n z ≤ 3 * exp (δ*n) := by
    unfold residueDensity at d
    linarith
  have lo := log_le_log (exp_pos _) a
  have hi := log_le_log (by positivity) b
  rw [log_exp,log_mul (by positivity) (by norm_num),log_mul (by positivity) m.ne',log_pow] at lo
  rw [log_mul (by positivity) m.ne',log_pow,log_mul (by norm_num) (exp_pos _).ne',log_exp] at hi
  refine ⟨m,?_⟩
  rw [abs_le,← sub_le_iff_le_add,le_div_iff₀ pos,← le_sub_iff_add_le,div_le_iff₀ pos]
  have cmp := mul_le_mul_of_nonneg_right small pos.le
  constructor <;> linarith [log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤3)]

/-- Along any moving sequence of unit residues the n-th root of
the mass tends to one third. This includes every fixed ternary unit. -/
theorem mass_limit (b : ℕ → ℝ)
    (h : ∀ᶠ n in atTop, ∃ z : ℕ, z%3 ≠ 0 ∧ cylinderMass n z = b n) :
    Tendsto (fun n => (b n)^((n:ℝ)⁻¹)) atTop (𝓝 (1/3:ℝ)) := by
  have t : Tendsto (fun n => log (b n) / n) atTop (𝓝 (-log 3)) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε he
    filter_upwards [h,quarter_mass_rate _ (half_pos he)] with n hn hm
    obtain ⟨z,hz,e⟩ := hn
    rw [Real.dist_eq,sub_neg_eq_add,← e]
    exact (hm z hz).2.trans_lt (half_lt_self he)
  have e := continuous_exp.continuousAt.tendsto.comp t
  rw [exp_neg,exp_log (by norm_num : (0:ℝ)<3),← one_div] at e
  apply e.congr'
  filter_upwards [h,quarter_mass_rate 1 one_pos] with n hn hm
  obtain ⟨z,hz,eq⟩ := hn
  rw [Function.comp_apply,← eq,rpow_def_of_pos (hm z hz).1,div_eq_mul_inv]

/-- Every tower gives one such sequence of residues. -/
theorem fixed_mass_limit (x : TernaryUnit) :
    Tendsto (fun n => cylinderMass n (x.val n) ^ ((n:ℝ)⁻¹)) atTop (𝓝 (1/3:ℝ)) := by
  apply mass_limit
  filter_upwards [eventually_gt_atTop 0] with n hn
  cases n with
  | zero => omega
  | succ n => exact ⟨_,x.unit _,rfl⟩

/-- At precision n ≥ 1 retain the canonical unit residues only. -/
def unitTable (n : ℕ) := (Finset.range (3^n)).filter fun z => z%3 ≠ 0

/-- Exactly two numbers in each consecutive triple are units. -/
theorem table_card (n : ℕ) : (unitTable (n+1)).card = 2*3^n := by
  have aux (m : ℕ) :
      ((Finset.range (m*3)).filter fun z => z%3 ≠ 0).card = 2*m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul,Finset.range_add_one,Finset.range_add_one,Finset.range_add_one]
      simp only [Finset.filter_insert, show (m*3+2)%3 ≠ 0 by omega,
        show (m*3+1)%3 ≠ 0 by omega, show m*3%3=0 by omega,ne_eq,
        not_false_eq_true,not_true_eq_false,ite_false,ite_true]
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp),ih]
      omega
  rw [unitTable,pow_succ]
  exact aux _

/-- All masses attained on the positive precision n+1 partition. -/
def massTable (n : ℕ) := (unitTable (n+1)).image (cylinderMass (n+1))

/-- The nonempty unit table always has two well-defined extrema. -/
theorem massTable_nonempty (n : ℕ) : (massTable n).Nonempty :=
  (Finset.card_pos.mp (by rw [table_card]; positivity : 0 < (unitTable (n+1)).card)).image _

/-- Both extreme masses have n-th root limit 1/3. The index used
for the initial element of each sequence is precision one. -/
theorem quarter_extremes :
    Tendsto (fun n => ((massTable n).min' (massTable_nonempty n))^((↑(n+1:ℕ):ℝ)⁻¹))
      atTop (𝓝 (1/3:ℝ)) ∧
    Tendsto (fun n => ((massTable n).max' (massTable_nonempty n))^((↑(n+1:ℕ):ℝ)⁻¹))
      atTop (𝓝 (1/3:ℝ)) := by
  have aux (b : ℕ → ℝ) (hb : ∀ n, b n ∈ massTable n) :
      Tendsto (fun n => b n ^ ((↑(n+1:ℕ):ℝ)⁻¹)) atTop (𝓝 (1/3:ℝ)) := by
    have t := mass_limit (fun n => b (n-1)) (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      cases n with
      | zero => omega
      | succ n =>
        obtain ⟨z,hz,e⟩ := Finset.mem_image.mp (hb n)
        exact ⟨z,(Finset.mem_filter.mp hz).2,e⟩)
    exact (tendsto_add_atTop_iff_nat 1).mpr t
  exact ⟨aux _ (fun n => Finset.min'_mem _ _),aux _ (fun n => Finset.max'_mem _ _)⟩

end Collatz.InverseTree
