module

public import Collatz.TiltPressure
import Mathlib.Tactic.Linarith

/-! Compactness for families whose time budget per gap is allowed to
vary. Take a joint limit of the budgets and cylinder probabilities.
Testing finite partial moments prevents any unjustified exchange
of a first moment with a pointwise limit. -/

@[expose] public section
noncomputable section
namespace StationaryWords
open Filter Topology Real

/-- At uniformly bounded budgets, a subsequence of both data converges.
Only the inequality on the limiting first moment is needed. -/
theorem budget_subsequence {a : ℕ → ℝ} {x : ℕ → Law} {A : ℝ}
    (h : ∀ i, Bounded (a i) (x i)) (cap : ∀ i, a i ≤ A) :
    ∃ b y, Bounded b y ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (a ∘ φ) atTop (𝓝 b) ∧ Tendsto (x ∘ φ) atTop (𝓝 y) := by
  have fit (i) : (a i,x i) ∈ Set.Icc (1:ℝ) A ×ˢ {y | Bounded A y} := by
    have d : x i ∈ domain := ⟨_,h i⟩
    exact ⟨⟨(mean_ge d).trans (Real.tsum_le_of_sum_le (moment_nonneg d) (h i).2.2),cap i⟩,
      (h i).1,(h i).2.1,fun s => ((h i).2.2 s).trans (cap i)⟩
  obtain ⟨⟨b,y⟩,mem,φ,inc,lim⟩ := (isCompact_Icc.prod (compact A)).tendsto_subseq
    (x := fun i => (a i,x i)) fit
  have ha : Tendsto (a ∘ φ) atTop (𝓝 b) := (continuous_fst.tendsto _).comp lim
  have hy : Tendsto (x ∘ φ) atTop (𝓝 y) := (continuous_snd.tendsto _).comp lim
  have bd : Bounded A y := mem.2
  refine ⟨b,y,⟨bd.1,bd.2.1,?_⟩,φ,inc,ha,hy⟩
  intro s
  have partials : Tendsto (fun n => ∑ i ∈ s, moment (x (φ n)) i) atTop
      (𝓝 (∑ i ∈ s, moment y i)) :=
    tendsto_finsetSum s fun i _ => (tendsto_pi_nhds.mp hy [i]).mul_const _
  exact le_of_tendsto_of_tendsto' partials ha (fun i => (h (φ i)).2.2 s)

namespace Tilt
variable (D : Tilt)

/-- Along growing sets of tests with vanishing errors every positive
block length survives in the limit. The limit law need not be periodic. -/
theorem test_limit {r b A : ℝ} {a e : ℕ → ℝ} {x : ℕ → Law} {y : Law}
    {φ : ℕ → ℕ} (inc : StrictMono φ) (cap : ∀ i, Bounded A (x i))
    (lim : Tendsto (x ∘ φ) atTop (𝓝 y)) (ha : Tendsto (a ∘ φ) atTop (𝓝 b))
    (he : Tendsto e atTop (𝓝 0)) (tests : ∀ i, D.Tests r i (e i) (a i) (x i)) :
    r*b - log D.w ≤ rate residual y := by
  unfold rate
  refine le_csInf ⟨_,1,Set.mem_Ici.mpr le_rfl,rfl⟩ ?_
  rintro _ ⟨n,hn,rfl⟩
  have pos : 0 < n := hn
  apply (le_div_iff₀ (Nat.cast_pos.mpr pos)).mpr
  rw [mul_comm]
  have low := (((ha.const_mul r).sub_const (log D.w)).const_mul (n:ℝ)).sub
    (((he.comp inc.tendsto_atTop).const_mul ((n:ℝ)+1)).mul ha)
  rw [mul_zero,zero_mul,sub_zero] at low
  apply le_of_tendsto_of_tendsto low (blocks.continuous A _ y (fun i => cap (φ i)) lim n)
  filter_upwards [inc.tendsto_atTop.eventually (eventually_ge_atTop n)] with i hi
  exact tests (φ i) n hi

/-- Finitely many approximate tests suffice to identify one observable
within any positive tolerance. A strictly excessive rate fails the tests
altogether. No threshold depends on the root or the number of gaps. -/
theorem finite_test {r ε : ℝ} (hr : D.t ≤ r) (u : List ℕ) (he : 0 < ε) :
    ∃ N : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ a x, Bounded a x → a ≤ D.ceiling →
      D.Tests r N η a x → r = D.t ∧ |x u - a*D.p*D.law u| < ε := by
  by_contra! fail
  let e (i : ℕ) := 1/((i:ℝ)+1)
  have ep (i : ℕ) : 0 < e i := by unfold e; positivity
  have zero : Tendsto e atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  choose a x h fit tests bad using fun i => fail i (e i) (ep i)
  have cap (i) : Bounded D.ceiling (x i) :=
    ⟨(h i).1,(h i).2.1,fun s => ((h i).2.2 s).trans (fit i)⟩
  obtain ⟨b,y,bd,φ,inc,ha,lim⟩ := budget_subsequence h fit
  obtain ⟨eq,rfl',mean⟩ := D.identify bd hr (D.test_limit inc cap lim ha zero tests)
  have near := ((tendsto_pi_nhds.mp lim u).sub
    ((ha.mul_const D.p).mul_const (D.law u))).abs
  rw [rfl',mean,one_mul,sub_self,abs_zero] at near
  obtain ⟨i,hi⟩ := (near.eventually_lt_const he).exists
  exact hi.not_ge (bad (φ i) eq)

end Tilt

end StationaryWords
