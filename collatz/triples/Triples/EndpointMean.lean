module

public import Triples.Narrow
import Mathlib.Tactic.Linarith

/-!
# The wide mean under the endpoint condition (Section 7)

Last-input selection only uses Segment. The last matching phase is
also present in the first turn of the periodic suffix. From there
the cycle level telescopes. This recovers the limiting lower bound
without applying selection to any shorter observation.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Grid

/-- Telescope the phase levels along the matched suffix. The omitted prefix costs at
most 4a in the scaled lower bound and the initial level costs at most twenty. -/
private theorem phase_cost {x s zN : ℕ → ℕ} {a N H K : ℕ}
    (d : Diagram x s N) (wide : 24 ≤ H) (size : H ≤ K)
    (matchAll : ∀ i, a ≤ i → i ≤ N → Matches (x i) (negRow (zN i)).z H)
    (room : a ≤ N) : 4*N ≤ 3*cost x K N + 4*a+20 := by
  have aux : ∀ i, a ≤ i → i ≤ N →
      4*i + level (zN i) ≤ 3*cost x K i + 4*a+20 := by
    intro i le hi
    induction i,le using Nat.le_induction with
    | base => have := (cycle_facts (zN a)).1; omega
    | succ i le ih =>
      have m := matchAll i le (by omega)
      have := d.rise i hi
      have e := (follow_cycle wide (d.odd _ hi) (by omega) (d.gap i hi) m
        (matchAll _ (by omega) hi)).2.2
      have low := copies_mono (x i) size
      rw [(neg_checked _).copies_eq wide m] at low
      have := (cycle_facts (zN i)).2.1
      have := ih (by omega)
      rw [cost]
      omega
  have := aux N room le_rfl
  omega

/-- Uniform in the start. The matching upper bound is supplied by
the excursion construction, which also satisfies Segment. -/
theorem endpoint_lower {ε η : ℝ} (pos : 0 < ε) (err : 0 < η) :
    ∃ M : ℕ, ∀ N K : ℕ, M ≤ N → (N : ℝ)^(1/2+ε) ≤ K →
      ∀ x, Segment x N → (upperMean-η)*N ≤ cost x K N := by
  obtain ⟨B,term⟩ := wide_terminal pos
  obtain ⟨E,he⟩ := exists_nat_gt (24/η+32)
  have ep : 32 ≤ E := by
    have := div_pos (by norm_num : (0 : ℝ) < 24) err
    exact_mod_cast (show (32 : ℝ) ≤ E by linarith)
  obtain ⟨L,select⟩ := term E ep
  obtain ⟨D,last⟩ := last_input graphs_checked pos
  obtain ⟨W,width⟩ := power_large (show 0 < 1/2+ε by linarith)
    (show (0 : ℝ) ≤ 2*(21*B+24 : ℕ) by positivity)
  obtain ⟨R,hr⟩ := exists_nat_gt (20/η)
  refine ⟨L+D+W+R+1,?_⟩
  intro N K big wide x path
  unfold upperMean
  have large := (div_lt_iff₀ err).mp (hr.trans_le (Nat.cast_le.mpr (by omega : R ≤ N)))
  -- Above the cycle mean the conclusion is immediate. Below it we need to locate
  -- the periodic suffix and control the length of the omitted prefix.
  by_cases cheap : 3*cost x K N ≤ 4*N
  · have prec : 21*B+24 ≤ K/2 := by
      have e := (width N (by omega)).trans_le wide
      have : 2*(21*B+24) < K := by exact_mod_cast e
      omega
    obtain ⟨s,d,start⟩ := path.diagram
    obtain ⟨z,i,p,early,room,hp,len,obs,step,rep,_,visit⟩ :=
      (select N K x s (by omega) wide path d start (by omega)).cycle
    have r : Repeating z s i p N B := ⟨room,hp,len,step,rep,visit⟩
    obtain ⟨j,m⟩ := last N K (by omega) wide x path (by omega)
    -- Identify the last observed numerator using the two matches at the same input. A
    -- congruence becomes equality once the possible difference is smaller than the
    -- modulus.
    have eq : z (N-1) = (negRow j).z := by
      apply signed_unique (Int.ModEq.trans
        (Int.ModEq.symm (obs (N-1) (by omega) (by omega))) m)
      have zle := r.bound (by omega : i ≤ N-1) (by omega)
      have jle := (cycle_facts j).2.2.2.1
      have hi := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) prec
      rw [pow_add] at hi
      have one : (1 : ℤ) ≤ 2^(21*B) := one_le_pow₀ (by decide)
      linarith [abs_sub (negRow j).z (z (N-1))]
    -- Move that phase back by whole periods. This starts the comparison near the
    -- beginning of the periodic suffix.
    obtain ⟨a,ha,lt,e⟩ := r.phase (by omega : i ≤ N-1) (by omega)
    have matchAll : ∀ t, a ≤ t → t ≤ N → ∃ j, Matches (x t) (negRow j).z (K/2) := by
      intro t lo hn
      have go : ∃ k, z t = (negRow k).z := by
        induction t,lo using Nat.le_induction with
        | base => exact ⟨j,e.symm.trans eq⟩
        | succ t ht ih =>
          obtain ⟨k,ek⟩ := ih (by omega)
          have link := step t (by omega) hn
          rw [ek] at link
          obtain ⟨_,odd,gp,rule,_⟩ := neg_checked k
          exact ⟨k+1,(link.unique ⟨odd,gp,rule⟩).2⟩
      obtain ⟨k,ek⟩ := go
      exact ⟨k,by rw [← ek]; exact obs _ (by omega) hn⟩
    choose! phase good using matchAll
    have cmp := phase_cost d (by omega) (by omega : K/2 ≤ K) good (by omega)
    have e : 24 ≤ (E : ℝ)*η := by
      have := (div_lt_iff₀ err).mp (show 24/η < E by linarith)
      linarith
    have small : (E : ℝ)*a ≤ 6*N := by
      exact_mod_cast (Nat.mul_le_mul_left E lt.le).trans early
    have val : (4 : ℝ)*N ≤ 3*cost x K N + 4*a+20 := by exact_mod_cast cmp
    linarith only [val,large,mul_le_mul_of_nonneg_right e (Nat.cast_nonneg a),
      mul_le_mul_of_nonneg_right small err.le]
  · have cmp : (4 : ℝ)*N < 3*cost x K N := by exact_mod_cast lt_of_not_ge cheap
    linarith

end Collatz.Triples
