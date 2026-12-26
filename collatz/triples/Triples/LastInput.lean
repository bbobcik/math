module

public import Triples.TurnMargin
public import Triples.Wide
import Mathlib.Tactic.Linarith

/-!
# Selection at the last input (Section 8)

A fixed additive allowance permits a second application to a prefix.
The terminal interval misses too few rows to absorb the excess of
any positive turn in divisions or any other negative turn in hits.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Grid

/-- At the given precision the input agrees with some phase of the negative
twelve-cycle. -/
def OnCycle (x H : ℕ) := ∃ j, Matches x (negRow j).z H

/-- Select the period bound first. This fixes both the detection
precision and the margin before the error parameter E is chosen. -/
theorem last_input (verified : Graphs) {ε : ℝ} (pos : 0 < ε) :
    ∃ M : ℕ, ∀ N K : ℕ, M ≤ N → (N : ℝ)^(1/2+ε) ≤ K →
      ∀ x, Segment x N → 3*cost x K N ≤ 4*N+64 → OnCycle (x (N-1)) (K/2) := by
  obtain ⟨B,term⟩ := wide_terminal pos
  obtain ⟨P,test⟩ := return_precision verified (21*B) B
  obtain ⟨δ,dp,dl,margin⟩ := return_margins B
  obtain ⟨E,he⟩ := exists_nat_gt (120/δ+32)
  have ep : 32 ≤ E := by
    have := div_pos (by norm_num : (0 : ℝ) < 120) dp
    exact_mod_cast (show (32 : ℝ) ≤ E by linarith)
  obtain ⟨L,select⟩ := term E ep
  obtain ⟨D,budget⟩ := drift (show 0 < δ/4 by positivity)
  obtain ⟨W,width⟩ := power_large (show 0 < 1/2+ε by linarith)
    (show (0 : ℝ) ≤ 2*P by positivity)
  obtain ⟨R,hr⟩ := exists_nat_gt (256/δ)
  refine ⟨L+D+W+R+64,?_⟩
  intro N K big wide x path cheap
  have prec : P ≤ K/2 := by
    have e := (width N (by omega)).trans_le wide
    have : 2*P < K := by exact_mod_cast e
    omega
  have large := (div_lt_iff₀ dp).mp (hr.trans_le (Nat.cast_le.mpr (by omega : R ≤ N)))
  obtain ⟨s,diagram,start⟩ := path.diagram
  obtain ⟨z,i,p,early,room,hp,len,obs,step,rep,_,visit⟩ :=
    (select N K x s (by omega) wide path diagram start (by omega)).cycle
  have r : Repeating z s i p N B := ⟨room,hp,len,step,rep,visit⟩
  obtain ⟨unit,gaps⟩ := margin p hp len
  -- The initial segment and an incomplete turn must fit inside the gain from the
  -- complete turns. The estimate uses the actual period p, bounded by B.
  have short : 20*((i : ℝ)+p) ≤ δ*N := by
    have e : 120 ≤ (E : ℝ)*δ := by
      have := (div_lt_iff₀ dp).mp (show 120/δ < E by linarith)
      linarith
    have early' : (E : ℝ)*(i+p : ℝ) ≤ 6*N := by exact_mod_cast early
    linarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ (i : ℝ)+p by positivity),
      mul_le_mul_of_nonneg_left early' dp.le]
  -- On a positive return the obstruction is the gap budget. Every complete turn uses
  -- more halvings than the limiting slope permits.
  by_cases positive : 0 < z i
  · have total := sum_turns (N := N) (i := i) hp (fun t => (s t : ℝ))
      (fun _ => by positivity) (show 0 ≤ slope+δ by linarith [slope_bounds.1]) (by
        intro a ha hn
        have gt := (r.turn ha hn).positive_slope (r.positive positive ha (by omega))
        have g := gaps _ gt
        simp only [fromTime,Nat.add_zero] at g
        rw [Nat.cast_sub (diagram.mono _ _ (by omega) hn)] at g
        linarith)
    have cmp := mul_le_mul_of_nonneg_right (show slope+δ ≤ 5 by linarith [slope_bounds.2])
      (show 0 ≤ (i : ℝ)+p by positivity)
    linarith only [total,cmp,short,large,budget N (by omega) x s path diagram start]
  by_cases good : optimal (z (N-1)) = true
  · obtain ⟨j,_,e⟩ := List.any_eq_true.mp good
    exact ⟨j,by rw [beq_iff_eq.mp e]; exact obs _ (by omega) (by omega)⟩
  -- For a negative suffix missing the distinguished cycle, use the cost surplus
  -- instead. At least one unit per turn suffices because the periods are bounded.
  have total := sum_turns (N := N) (i := i) hp (fun t => 3*(cost x (K/2) t : ℝ))
    (fun _ => by positivity) (show 0 ≤ 4+δ by positivity) (by
      intro a ha hn
      have pay := test _ prec _ (fromTime x a) _ _ (r.turn ha hn) len
        (r.bound ha (by omega)) (fun j hj => obs (a+j) (by omega) (by omega))
      have lt := pay.2 (r.negative positive ha (by omega))
        (fun j hj => r.away (by simpa using good) (by omega) (by omega))
      have h : (4 : ℝ)*p+1 ≤ 3*cost (fromTime x a) (K/2) p := by exact_mod_cast lt
      rw [cost_split,Nat.cast_add]
      linarith)
  have upper : (3 : ℝ)*cost x (K/2) N ≤ 4*N+64 := by
    have := cost_mono x N (show K/2 ≤ K by omega)
    exact_mod_cast (show 3*cost x (K/2) N ≤ 4*N+64 by omega)
  linarith only [total,short,large,upper,mul_le_mul_of_nonneg_right dl
    (show 0 ≤ (i : ℝ)+p by positivity)]

end Collatz.Triples
