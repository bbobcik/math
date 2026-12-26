module

public import Triples.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Windows of exponent greater than one half (Section 7)

Take m to be the ceiling of N^γ, with γ strictly between one half
and the prescribed exponent. Choose β below one with γ(1+β)>1.
The choice is made before the terminal period bound. In particular
that bound is uniform as the allowed initial proportion decreases.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Real

/-- An elementary threshold for any positive real power. -/
theorem power_large {d : ℝ} (pos : 0 < d) {C : ℝ} (nonneg : 0 ≤ C) :
    ∃ L : ℕ, ∀ n : ℕ, L ≤ n → C < (n : ℝ)^d := by
  obtain ⟨L,h⟩ := exists_nat_gt (C^d⁻¹)
  refine ⟨L,fun n le => ?_⟩
  have cmp := Real.rpow_lt_rpow (by positivity) (h.trans_le (Nat.cast_le.mpr le)) pos
  rwa [Real.rpow_inv_rpow nonneg pos.ne'] at cmp

/-- Compare the two exponents after absorbing an arbitrary constant. -/
theorem power_gap {a b C : ℝ} (lt : a < b) (nonneg : 0 ≤ C) :
    ∃ L : ℕ, ∀ n : ℕ, L ≤ n → C*(n : ℝ)^a < (n : ℝ)^b := by
  obtain ⟨L,h⟩ := power_large (sub_pos.mpr lt) nonneg
  refine ⟨L+1,fun n le => ?_⟩
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have cmp := mul_lt_mul_of_pos_right (h n (by omega)) (by positivity : 0 < (n : ℝ)^a)
  rwa [← Real.rpow_add np,sub_add_cancel] at cmp

/-- The ceiling costs at most a factor two. All three comparisons
apply at once and none depends on the path or observed width. -/
private theorem wide_scale {γ β ε c : ℝ} (gp : 0 < γ) (gl : γ < 1)
    (gw : γ < 1/2+ε) (bp : 0 < β) (gain : 1 < γ*(β+1))
    (cp : 0 < c) (E R : ℕ) :
    ∃ L : ℕ, ∀ N K : ℕ, L ≤ N → (N : ℝ)^(1/2+ε) ≤ K →
      ∃ m : ℕ, R ≤ m ∧ 8*E*m ≤ N ∧ 256*E*m ≤ K ∧ (2 : ℝ)*N < c*mass β m := by
  obtain ⟨a,ha⟩ := power_large gp (Nat.cast_nonneg R)
  obtain ⟨b,hb⟩ := power_gap gl (by positivity : (0 : ℝ) ≤ 16*E)
  obtain ⟨d,hd⟩ := power_gap gw (by positivity : (0 : ℝ) ≤ 512*E)
  obtain ⟨e,he⟩ := power_gap gain (by positivity : (0 : ℝ) ≤ 2/c)
  refine ⟨a+b+d+e+1,?_⟩
  intro N K le width
  -- Rounding up preserves the lower bounds on the auxiliary scale. For the upper
  -- bounds we can afford the factor two since the unrounded scale is at least one.
  let m := ⌈(N : ℝ)^γ⌉₊
  have np : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have one : 1 ≤ (N : ℝ)^γ := Real.one_le_rpow np gp.le
  have low : (N : ℝ)^γ ≤ m := Nat.le_ceil _
  have high : (m : ℝ) ≤ 2*(N : ℝ)^γ := by
    have h : (m : ℝ) < (N : ℝ)^γ+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have cmp := mul_le_mul_of_nonneg_left high (Nat.cast_nonneg E)
  refine ⟨m,Nat.cast_le.mp ((ha N (by omega)).le.trans low),?_,?_,?_⟩
  · have h := hb N (by omega)
    rw [Real.rpow_one] at h
    exact_mod_cast (show (8 : ℝ)*E*m ≤ N by linarith only [h,cmp])
  · have h := (hd N (by omega)).trans_le width
    exact_mod_cast (show (256 : ℝ)*E*m ≤ K by linarith only [h,cmp])
  · have h := he N (by omega)
    rw [Real.rpow_one,Real.rpow_mul (by positivity),div_mul_eq_mul_div,
      div_lt_iff₀ cp] at h
    have mp : 0 < (m : ℝ) := by linarith
    have powLe := Real.rpow_le_rpow (by positivity) low (by positivity : 0 ≤ β+1)
    rw [Real.rpow_add_one mp.ne'] at powLe
    unfold mass
    linarith only [h,mul_le_mul_of_nonneg_left powLe cp.le]

/-- Every sufficiently wide low-cost path has a single periodic
signed suffix. The bound B depends only on ε, while the onset may
also depend on E. This statement includes endpoint-only paths. -/
theorem wide_terminal {ε : ℝ} (pos : 0 < ε) :
    ∃ B : ℕ, ∀ E : ℕ, 32 ≤ E → ∃ L : ℕ, ∀ (N K : ℕ) (x s : ℕ → ℕ),
      L ≤ N → (N : ℝ)^(1/2+ε) ≤ K → Segment x N → Diagram x s N → s 0 = 0 →
      cost x K N ≤ 2*N → Terminal x s N (K/2) E B := by
  -- Leave room on both sides of the intermediate scale. It must fit inside the window
  -- while its mass grows faster than the entire time budget.
  let δ := min ε (1/4)
  have dp : 0 < δ := by unfold δ; positivity
  have dl : δ ≤ 1/4 := min_le_right _ _
  have de : δ ≤ ε := min_le_left _ _
  let γ := 1/2+δ/2
  let β := 1-δ
  have bp : 0 < β := by unfold β; linarith
  have gain : 1 < γ*(β+1) := by
    unfold γ β
    nlinarith
  -- Fix the period bound before the accuracy parameter E. Later arguments need one
  -- finite list of possible periods as E varies.
  obtain ⟨B,c,hc,bound⟩ := terminal_at_scale bp (by unfold β; linarith)
  refine ⟨B,?_⟩
  intro E ep
  obtain ⟨R,hr⟩ := bound E ep
  obtain ⟨L,hL⟩ := wide_scale (ε := ε) (by unfold γ; positivity : 0 < γ)
    (by unfold γ; linarith) (by unfold γ; linarith) bp gain hc E R
  refine ⟨L,?_⟩
  intro N K x s size room path p start cheap
  obtain ⟨m,big,time,wide,large⟩ := hL N K size room
  exact hr N K m x s big time wide large p (path.coarse p start) cheap

end Collatz.Triples
