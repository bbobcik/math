module

public import Collatz.UniquePressure
public import Collatz.TiltedGaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At zero residual entropy a single gap costs more than the odd reward.
At positive residual entropy the ternary output costs at least log 3 per
gap, and geometric cross entropy detects every change of law. -/

@[expose] public section
noncomputable section
namespace StationaryWords.Tilt
open Real
variable (D : Tilt)

/-- At the optimal price there is no freedom to change even one cylinder
of the limiting gap law. This applies also to non-extreme laws. -/
theorem rigidity {x : Law} (hx : x ∈ domain) :
    rate residual x - D.t * mean x ≤ -log D.w ∧
    (-log D.w ≤ rate residual x - D.t * mean x → x = D.law) := by
  apply unique_pressure D.t_pos _ hx
  intro y hy ex
  by_cases pos : 0 < rate residual y
  · have digit := full_trits hy ex pos
    unfold tritRate at digit
    have comp := D.source.rigidity hy
    change rate Word.joint y ≤ log 3 - log D.w + mean y * D.t ∧
      (rate Word.joint y = log 3 - log D.w + mean y * D.t → y = D.law) at comp
    exact ⟨by linarith [comp.1],fun h => comp.2 (by linarith [comp.1])⟩
  have strict : rate residual y - D.t * mean y < -log D.w := by
    linarith [D.discount,mul_le_mul_of_nonneg_left (mean_ge hy) D.t_pos.le]
  exact ⟨strict.le,fun h => (strict.not_ge h).elim⟩

/-- Bounded moments control the mean only from above in a cylinder limit.
A full growth rate rules out any loss of mean, as well as a larger rate. -/
theorem identify {x : Law} {a r : ℝ} (h : Bounded a x) (hr : D.t ≤ r)
    (hi : r*a - log D.w ≤ rate residual x) :
    r = D.t ∧ x = D.law ∧ a * D.p = 1 := by
  have hx : x ∈ domain := ⟨a,h⟩
  have lo : mean x ≤ a := Real.tsum_le_of_sum_le (moment_nonneg hx) h.2.2
  have pos := zero_lt_one.trans_le ((mean_ge hx).trans lo)
  obtain ⟨cap,eq⟩ := D.rigidity hx
  have price := mul_le_mul_of_nonneg_left lo D.t_pos.le
  have pay := mul_le_mul_of_nonneg_right hr pos.le
  have ax : a = mean x := le_antisymm
    ((mul_le_mul_iff_right₀ D.t_pos).mp (by linarith)) lo
  have law := eq (by linarith)
  refine ⟨le_antisymm ((mul_le_mul_iff_left₀ pos).mp (by linarith)) hr,law,?_⟩
  rw [ax,law,D.mean_p]

/-- Tests at finitely many block lengths. The error is proportional to the
tick budget per gap, so it can absorb losses measured per tick. -/
def Tests (r : ℝ) (N : ℕ) (η a : ℝ) (x : Law) : Prop :=
  ∀ n ≤ N, n * (r*a - log D.w) - ((n:ℝ)+1)*η*a ≤ residual x n

/-- A common upper bound for the mean budget of a near-optimal family. -/
def ceiling := (1 / (1 - exp (-(D.t/2))) + log D.w) / (D.t/4)

/-- The one-gap test precludes sparse odd counts. This estimate uses no
lower bound on the number of gap symbols per tick. -/
theorem confine {r η a : ℝ} {x : Law} (h : Bounded a x) (hr : D.t ≤ r)
    (small : η ≤ D.t/8) (one : D.Tests r 1 η a x) : a ≤ D.ceiling := by
  have hx : x ∈ domain := ⟨a,h⟩
  have low : mean x ≤ a := Real.tsum_le_of_sum_le (moment_nonneg hx) h.2.2
  have nonneg := zero_le_one.trans ((mean_ge hx).trans low)
  have first := one 1 le_rfl
  rw [Nat.cast_one] at first
  apply (le_div_iff₀ (by linarith [D.t_pos] : 0 < D.t / 4)).mpr
  linarith [blocks.first x hx,entropy_affine (half_pos D.t_pos) hx,
    mul_le_mul_of_nonneg_right hr nonneg,mul_le_mul_of_nonneg_right small nonneg,
    mul_le_mul_of_nonneg_left low D.t_pos.le]

end StationaryWords.Tilt
