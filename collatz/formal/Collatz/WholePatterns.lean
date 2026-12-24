module

public import Collatz.RarePaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! First obtain an exponential bound for errors on the whole path.
We work with unnormalized masses until the very last step. In particular
this bound needs only the entropy upper argument. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords Filter Real Finset
open scoped Classical

/-- At scale k an error ηk on a count has an exponential penalty.
Separate the two signs before summing the errors over a layer. -/
theorem rare_counts (D : Tilt) (u : List Bool) {η : ℝ} (pos : 0 < η) :
    RarePaths D D.t (fun k b =>
      k * patternProb D.p u + η*k < (hits u b : ℝ) ∨
      (hits u b : ℝ) < k * patternProb D.p u - η*k) := by
  obtain ⟨d,hd,h⟩ := stable_mean D u η pos
  have ne {k : ℕ} {s : Finset (List Bool)}
      (hi : exp ((D.t-d)*k) ≤ pathMass D.w s) : s.Nonempty := by
    by_contra! empty
    rw [empty,show pathMass D.w ∅ = 0 by simp [pathMass]] at hi
    exact (exp_pos _).not_ge hi
  apply RarePaths.or
  · apply rare_of_layers
    refine ⟨d,hd,?_⟩
    filter_upwards [h] with k hk z m hz mk s hs hc big fail
    have cap := (abs_le.mp (hk z m hz mk s hs hc big)).2
    have strict := sum_lt_sum_of_nonempty (ne big) fail
    rw [sum_const,nsmul_eq_mul] at strict
    unfold hitSum at cap
    linarith
  apply rare_of_layers
  refine ⟨d,hd,?_⟩
  filter_upwards [h] with k hk z m hz mk s hs hc big fail
  have cap := (abs_le.mp (hk z m hz mk s hs hc big)).1
  have strict := sum_lt_sum_of_nonempty (ne big) fail
  rw [sum_const,nsmul_eq_mul] at strict
  unfold hitSum at cap
  linarith

/-- A fixed denominator correction costs only a bounded number of
occurrences. Here the number of possible starts is exactly k+1−l. -/
theorem frequency_error (u : List Bool) (p : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ b : List Bool, b.length = k →
      ε < |frequency u b - patternProb p u| →
        k * patternProb p u + ε/2*k < (hits u b : ℝ) ∨
        (hits u b : ℝ) < k * patternProb p u - ε/2*k := by
  let q := patternProb p u
  let l := (u.length:ℝ)
  have late : Tendsto (fun k : ℕ => ε/2*k) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos he)
  filter_upwards [eventually_ge_atTop u.length,
    late.eventually (eventually_ge_atTop (ε*(l-1)+|(l-1)*q|))] with k hk pay b hb err
  have denom : 0 < ((k+1-u.length:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  rw [frequency,hb,div_sub' denom.ne',abs_div,abs_of_pos denom,
    lt_div_iff₀ denom,lt_abs,Nat.cast_sub (by omega : u.length ≤ k+1),Nat.cast_succ] at err
  have cost := abs_le.mp (le_refl |(l-1)*q|)
  unfold l q at pay cost
  rcases err with up | down
  · left; linarith
  right; linarith

/-- The probability numerator on a single full interval has a strictly
smaller uniform growth rate than the pressure. -/
theorem rare_frequency (D : Tilt) (u : List Bool) {ε : ℝ} (he : 0 < ε) :
    RarePaths D D.t (fun _ b => ε < |frequency u b - patternProb D.p u|) := by
  obtain ⟨d,hd,h⟩ := rare_counts D u (half_pos he)
  refine ⟨d,hd,?_⟩
  filter_upwards [h,frequency_error u D.p he] with k hk err z hz
  apply le_trans _ (hk z hz)
  apply pathMass_mono D.pos.le
  intro b hb
  simp only [mem_filter] at hb ⊢
  exact ⟨hb.1,err b (length_of_mem_paths hb.1) hb.2⟩

end Collatz.InverseTree
