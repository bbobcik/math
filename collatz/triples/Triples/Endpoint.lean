module

public import Triples.ExactUpper
import Mathlib.Tactic.Linarith

/-!
# Failure of the correction with only an endpoint test (Section 8)

Rotate to the four zero-cost inputs before the phase 2743. Their
eight divisions create an initial loss, recovered by 85 full turns.
The lift has distinct inputs by a lower bound on aligned values.
-/

@[expose] public section
namespace Collatz.Triples

/-- Without prefix growth, keep all aligned values large enough
to dominate every possible affine error. -/
theorem lift_segment (s : ℕ → ℕ) (N K : ℕ) (time : 0 < N) (start : s 0 = 0)
    (inc : ∀ i < N, s i < s (i+1)) (slopeOK : 2^(s N) ≤ 3^N)
    (pos : 0 < K) (z : ℤ) (odd : z%2 = 1) :
    ∃ x, Segment x N ∧ x 0 < x N ∧ Diagram x s N ∧ Matches (x N) z K := by
  obtain ⟨x,p,big,_,last⟩ := lift_diagram s N (4^N*2^(s N)*2^(s N)) K inc pos z odd
  have high : ∀ i ≤ N, 4^N*2^(s N)*2^(s N) < aligned x s i := by
    intro i hi
    obtain ⟨e,eq,_⟩ := p.affine 0 i (by omega)
    rw [Nat.zero_add] at eq
    rw [eq,aligned,start,pow_zero,one_mul]
    exact big.trans_le ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_right _ _))
  have before : ∀ i ≤ N, 1 < x i := by
    intro i hi
    have low := Nat.le_mul_of_pos_left (2^(s N)) (by positivity : 0 < (4 : ℕ)^N)
    have cmp := Nat.pow_le_pow_right (by decide : 0 < 2) (p.mono i N hi le_rfl)
    apply Nat.lt_of_mul_lt_mul_left (a := 2^(s i))
    rw [Nat.mul_one]
    exact ((cmp.trans low).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans_lt (high i hi)
  -- Only the final comparison needs the slope hypothesis. Interior rows may fall
  -- below the initial value.
  have above : x 0 < x N := by
    obtain ⟨e,eq,_,large⟩ := p.affine 0 N (by omega)
    simp only [aligned,Nat.zero_add,start,pow_zero,one_mul] at eq
    have cmp := Nat.mul_le_mul_right (x 0) slopeOK
    exact Nat.lt_of_mul_lt_mul_left (show 2^(s N)*x 0 < 2^(s N)*x N by
      have := large time; omega)
  refine ⟨x,⟨p.odd 0 (by omega),before 0 (by omega),fun i hi => before i hi.le,
    fun i hi => ⟨p.odd _ hi,_,Nat.sub_pos_of_lt (inc i hi),p.gap i hi⟩,
    ?_,above.le⟩,above,p,last⟩
  intro i j lt hi same
  -- A repeated value would force a gap between the integer multipliers of
  -- at least one. The large lift makes that gap dominate the affine remainder.
  obtain ⟨e,eq,bound,positive⟩ := p.affine i (j-i) (by omega)
  rw [Nat.add_sub_of_le lt.le,aligned,aligned,← same,← Nat.mul_assoc] at eq
  have pe := positive (by omega)
  have strict := Nat.lt_of_mul_lt_mul_right (show 3^(j-i)*2^(s i)*x i < 2^(s j)*x i by omega)
  have diff := Nat.mul_le_mul_right (x i) (show 3^(j-i)*2^(s i)+1 ≤ 2^(s j) from strict)
  rw [Nat.add_mul,one_mul] at diff
  have limit := bound.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide : 0 < 4) (by omega : j-i ≤ N)))
  have low := high i (by omega)
  unfold aligned at low
  have minX := Nat.mul_le_mul_left (x i) (by
    exact Nat.pow_le_pow_right (by decide) (p.mono i N (by omega) le_rfl) :
    2^(s i) ≤ 2^(s N))
  rw [Nat.mul_comm (x i)] at minX
  have more := Nat.lt_of_mul_lt_mul_right (low.trans_le minX)
  omega

/-- Start the negative cycle at phase eight to put four consecutive zero charges
first. -/
def rotated (i : ℕ) := negRow (8+i)

/-- Each complete turn contributes nineteen halvings and sixteen hits. The final four
rows add eight halvings and no hits. -/
theorem rotated_totals (r : ℕ) :
    gaps rotated (12*r+4) = 19*r+8 ∧ charges rotated (12*r+4) = 16*r ∧
    target (12*r+4) = 16*r+5 := by
  induction r with
  | zero => decide +kernel
  | succ r ih =>
    have add : ∀ f : Template → ℕ, prefixSum (fun i => f (rotated i)) (12*r+4+12) =
        prefixSum (fun i => f (rotated i)) (12*r+4) + prefixSum (fun i => f (rotated i)) 12 :=
      fun f => period_sum _ (fun j => congrArg f (neg_period (8+j))) _
    have g : gaps rotated (12*r+4+12) = gaps rotated (12*r+4)+19 := add Template.gap
    have c : charges rotated (12*r+4+12) = charges rotated (12*r+4)+16 := add Template.charge
    rw [show 12*(r+1)+4 = 12*r+4+12 by omega,g,c,target_turn]
    omega

/-- The endpoint condition alone admits a cheaper rotation. A sufficiently large lift
rises overall but violates the prefix condition in its initial four steps. -/
theorem endpoint_counterexample {r K : ℕ} (long : 85 ≤ r) (wide : 24 ≤ K) :
    ∃ x, Segment x (12*r+4) ∧ x 0 < x (12*r+4) ∧
      cost x K (12*r+4) = 16*r ∧ target (12*r+4) = 16*r+5 := by
  have cmp : 2^(19*r+8) ≤ 3^(12*r+4) := by
    induction r,long using Nat.le_induction with
    | base => decide +kernel
    | succ r _ ih =>
      rw [show 19*(r+1)+8 = 19*r+8+19 by omega,show 12*(r+1)+4 = 12*r+4+12 by omega,
        pow_add,pow_add (3 : ℕ)]
      exact Nat.mul_le_mul ih (by decide)
  have ok : ∀ i, Checked (rotated i) (rotated (i+1)) := fun i => neg_checked (8+i)
  obtain ⟨g,c,e⟩ := rotated_totals r
  obtain ⟨x,p,above,d,last⟩ := lift_segment (gaps rotated) (12*r+4) K (by omega) rfl
    (fun i _ => Nat.lt_add_of_pos_right (ok i).2.2.1) (g.symm ▸ cmp) (by omega)
    _ (ok (12*r+4)).1
  exact ⟨x,p,above,(imitation_cost d rotated ok (fun _ _ => Nat.add_sub_cancel_left _ _)
    wide last).trans c,e⟩

end Collatz.Triples
