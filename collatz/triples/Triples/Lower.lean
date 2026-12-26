module

public import Triples.Drift
import Mathlib.Tactic.Linarith

/-!
# The lower mean for any growing window (Section 4)

The division budget and the mixed inequality are uniform over starts.
We combine them before taking any limit. This also covers the
relaxation with only an endpoint comparison.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Real

/-- Two strict integer comparisons suffice to separate the means.
The first one is also the growth surplus of the twelve-step template. -/
theorem slope_bounds : 19/12 < slope ∧ slope < 5/3 := by
  have lp : 0 < log 2 := log_pos (by norm_num)
  have a := log_lt_log (by positivity) (by norm_num : (2 : ℝ)^19 < 3^12)
  have b := log_lt_log (by positivity) (by norm_num : (3 : ℝ)^3 < 2^5)
  rw [log_pow,log_pow] at a b
  unfold slope
  rw [lt_div_iff₀ lp,div_lt_iff₀ lp]
  norm_num at a b
  constructor <;> linarith

/-- The two regimes are strictly separated, so a mixture with the prescribed growth
rate has a genuine cost advantage. -/
theorem means_separated : lowerMean < upperMean := by
  unfold lowerMean upperMean
  linarith [slope_bounds.1]

/-- Every length and width beyond a common threshold. Full precision
for a single fixed finite cycle is never assumed of arbitrary inputs. -/
theorem growing_lower (tests : ∀ A L, ∃ P, CycleTest A L P)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ M : ℕ, ∀ N K : ℕ, M ≤ N → M ≤ K → ∀ x, Segment x N →
      (lowerMean-ε)*N ≤ (cost x K N : ℝ) := by
  obtain ⟨E,he⟩ := exists_nat_gt (100/ε)
  have ep : (0 : ℝ) < E := lt_trans (by positivity) he
  obtain ⟨L,hl⟩ := finite_mixed tests E (by exact_mod_cast ep)
  obtain ⟨D,hd⟩ := drift (by positivity : 0 < ε/24)
  refine ⟨max L D,?_⟩
  intro N K hn hk x p
  obtain ⟨s,d,start⟩ := p.diagram
  by_cases cheap : cost x K N ≤ 2*N
  · have mixed : (E : ℝ)*(61*N) ≤ E*(3*(cost x K N : ℝ)+36*s N)+100*N := by
      exact_mod_cast hl N K x s (by omega) (by omega) d start (p.coarse d start) cheap
    have budget := hd N (by omega) x s p d start
    have err := mul_le_mul_of_nonneg_right ((div_lt_iff₀ pos).mp he).le (Nat.cast_nonneg N)
    apply le_of_mul_le_mul_left _ ep
    unfold lowerMean
    linarith only [mixed,mul_le_mul_of_nonneg_left budget ep.le,err,
      show 0 ≤ (E : ℝ)*ε*N by positivity]
  · have high : (2 : ℝ)*N ≤ cost x K N := by exact_mod_cast (le_of_not_gt (fun h => cheap h.le))
    apply le_trans _ high
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have := means_separated
    unfold upperMean at this
    linarith

end Collatz.Triples
