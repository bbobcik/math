module

public import Collatz.FiniteMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stationary limits of occupation averages

Average a transition over a finite horizon. Limit expectations
are invariant, even when the starting distribution varies.
-/

@[expose] public section
noncomputable section
namespace FiniteMean
open Filter Topology Finset
variable {X : Type}

/-- A transition acts on observations by conditional expectation. -/
structure Kernel (X : Type) where
  /-- Expected value of an observation after one step, as a function of the start. -/
  act : (X → ℝ) → X → ℝ
  /-- At each start the transition acts as a probability mean. -/
  prob (x : X) : Prob (fun f => act f x)
  /-- Iteration preserves the class of finite-range tests. -/
  simple {f : X → ℝ} : Simple f → Simple (act f)

namespace Kernel
variable (P : Kernel X) {μ : Mean X} {f g : X → ℝ}

/-- An invariant probability gives the same expectation before and after a transition. -/
def Fixed (μ : Mean X) := Prob μ ∧ ∀ f, Simple f → μ (P.act f) = μ f

/-- One step of the kernel takes a probability to another probability. -/
theorem push (h : Prob μ) : Prob (fun f => μ (P.act f)) := by
  constructor
  · intro c
    rw [show P.act (fun _ => c) = fun _ => c from funext fun x => (P.prob x).const c, h.const]
  · intro f g hf hg le
    exact h.mono (P.simple hf) (P.simple hg) fun x => (P.prob x).mono hf hg le
  · intro f g hf hg
    rw [show P.act (fun x => f x + g x) = fun x => P.act f x + P.act g x from
      funext fun x => (P.prob x).add hf hg, h.add (P.simple hf) (P.simple hg)]
  intro c f hf
  rw [show P.act (fun x => c * f x) = fun x => c * P.act f x from
    funext fun x => (P.prob x).scale c hf, h.scale _ (P.simple hf)]

/-- The distribution after any finite number of transitions is normalized. -/
theorem iterate (h : Prob μ) (n : ℕ) : Prob (fun f => μ (P.act^[n] f)) := by
  induction n with
  | zero => exact h
  | succ n ih => exact P.push ih

/-- Repeated transitions keep finite-range observables in the domain of the mean. -/
theorem finite_iterate (hf : Simple f) (n : ℕ) : Simple (P.act^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact P.simple ih

/-- Expected reward at a uniformly selected time before n transitions. -/
def occupation (μ : Mean X) (n : ℕ) : Mean X :=
  fun f => (∑ i ∈ range n, μ (P.act^[i] f)) / n

/-- A positive horizon lets us normalize the sum of successive distributions. -/
theorem prob_occupation (h : Prob μ) {n : ℕ} (hn : 0 < n) :
    Prob (P.occupation μ n) := by
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro c
    have e (i : ℕ) : μ (P.act^[i] (fun _ => c)) = c := (P.iterate h i).const _
    simp [occupation, e, mul_div_cancel_left₀ _ pos.ne']
  · intro f g hf hg le
    exact div_le_div_of_nonneg_right
      (sum_le_sum fun i _ => (P.iterate h i).mono hf hg le) pos.le
  · intro f g hf hg
    have e (i : ℕ) : μ (P.act^[i] (fun x => f x + g x)) =
        μ (P.act^[i] f) + μ (P.act^[i] g) := (P.iterate h i).add hf hg
    simp only [occupation, e, sum_add_distrib, add_div]
  intro c f hf
  have e (i : ℕ) : μ (P.act^[i] (fun x => c * f x)) = c * μ (P.act^[i] f) :=
    (P.iterate h i).scale c hf
  simp only [occupation, e, ← mul_sum, mul_div_assoc]

/-- The expected contribution of the two ends of the interval vanishes. -/
theorem ends {u : ℕ → Mean X} (hu : ∀ n, Prob (u n)) (hf : Simple f) :
    Tendsto (fun n => P.occupation (u n) n (P.act f) - P.occupation (u n) n f)
      atTop (𝓝 0) := by
  obtain ⟨a, b, cap⟩ := hf.bounds
  have low : Tendsto (fun n : ℕ => (a - b) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have high : Tendsto (fun n : ℕ => (b - a) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have eq (n : ℕ) : P.occupation (u n) n (P.act f) - P.occupation (u n) n f =
      (u n (P.act^[n] f) - u n f) / n := by
    unfold occupation
    rw [← sub_div, ← sum_sub_distrib]
    exact congrArg (fun x : ℝ => x / n) (sum_range_sub (fun i => u n (P.act^[i] f)) n)
  simp_rw [eq]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le low high
  · intro n
    exact div_le_div_of_nonneg_right (sub_le_sub ((P.iterate (hu n) n).bound hf cap).1
      ((hu n).bound hf cap).2) (Nat.cast_nonneg _)
  intro n
  exact div_le_div_of_nonneg_right (sub_le_sub ((P.iterate (hu n) n).bound hf cap).2
    ((hu n).bound hf cap).1) (Nat.cast_nonneg _)

/-- Extract a stationary expectation from any unbounded sequence of horizons. -/
theorem stationary_limit {u : ℕ → Mean X} (hu : ∀ n, Prob (u n))
    {L : Filter ℕ} [L.NeBot] (hl : L ≤ atTop) :
    ∃ (M : Filter ℕ) (ν : Mean X), M.NeBot ∧ M ≤ L ∧ P.Fixed ν ∧
      ∀ f, Simple f → Tendsto (fun n => P.occupation (u n) n f) M (𝓝 (ν f)) := by
  obtain ⟨M, ν, ne, sub, h, lim⟩ := compact (u := fun n => P.occupation (u n) n)
    (((eventually_gt_atTop 0).filter_mono hl).mono fun n hn => P.prob_occupation (hu n) hn)
  refine ⟨M, ν, ne, sub, ⟨h, ?_⟩, lim⟩
  intro f hf
  exact sub_eq_zero.mp (tendsto_nhds_unique ((lim _ (P.simple hf)).sub (lim f hf))
    ((P.ends hu hf).mono_left (sub.trans hl)))

/-- A strict upper bound for every stationary mean is eventually
valid uniformly over all initial states. -/
theorem uniform (hf : Simple f) {c : ℝ} (h : ∀ μ, P.Fixed μ → μ f < c) :
    ∀ᶠ n : ℕ in atTop, ∀ x : X, P.occupation (fun g => g x) n f < c := by
  by_contra! frequent
  obtain ⟨n, x, _⟩ := frequent.exists
  have : Nonempty X := ⟨x⟩
  let u := fun n x => P.occupation (fun g => g x) n f
  choose! z bad using (show ∀ n, (∃ x, c ≤ u n x) → ∃ x, c ≤ u n x from fun _ h => h)
  let L := atTop ⊓ 𝓟 {n | ∃ x, c ≤ u n x}
  have : L.NeBot := frequently_iff_neBot.mp frequent
  obtain ⟨M, ν, ne, sub, fixed, lim⟩ := P.stationary_limit (fun n => point (z n))
    (show L ≤ atTop from inf_le_left)
  have ev : ∀ᶠ n in M, ∃ x, c ≤ u n x := le_principal_iff.mp (sub.trans inf_le_right)
  exact (h ν fixed).not_ge (ge_of_tendsto (lim f hf) (ev.mono bad))

end Kernel
end FiniteMean
