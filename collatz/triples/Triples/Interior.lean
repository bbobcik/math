module

public import Triples.Seed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An interior change forces many earlier changes (Section 5)

The observed rectangle has m+1 rows and 6m columns. In its first
half either every gap after a low mark is short or one such mark
starts a long run. The two estimates have different natural scales.
The scale comparison below keeps both constants uniform in m.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples
open Finset

/-- Comparison of powers at two integer scales. -/
theorem mass_compare {β : ℝ} (hb : 0 < β) {m n d : ℕ} (size : m ≤ d*n) :
    mass β m ≤ ((d : ℝ)^β*d)*mass β n := by
  have cmp : (m : ℝ) ≤ d*n := by exact_mod_cast size
  unfold mass
  apply (mul_le_mul (Real.rpow_le_rpow (by positivity) cmp hb.le) cmp
    (by positivity) (by positivity)).trans
  rw [Real.mul_rpow (by positivity) (by positivity)]
  exact le_of_eq (by ring)

/-- If we see only short gaps, the first half of the rows alone
bracket enough columns for the area estimate at scale 5m. -/
private theorem short_area {m : ℕ} (size : 3 ≤ m) :
    2*(1/512 : ℝ)*(5*m : ℕ)*(5*m : ℕ) ≤
      ((∑ _i ∈ range (m/2+1), m/2 : ℕ) : ℝ) := by
  rw [sum_const,card_range,smul_eq_mul]
  have low : (m : ℝ) ≤ 3*(↑(m/2 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 3*(m/2) by omega)
  push_cast
  nlinarith [mul_self_le_mul_self (Nat.cast_nonneg m) low]

/-- A fixed fraction of m supplies enough room for a leading copy,
yet costs arbitrarily little in the age estimate. -/
private theorem choose_scale {ρ : ℝ} (hr : 0 < ρ) :
    ∃ D : ℕ, 256 ≤ D ∧ ∀ m : ℕ, D ≤ m →
      0 < m/D ∧ 2*(128*(m/D)+1) ≤ m ∧
      ((128*(m/D)+1 : ℕ) : ℝ) ≤ ρ*(5*m : ℕ) ∧ m ≤ (2*D)*(128*(m/D)) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (129/ρ)
  let D := d+512
  have big : 512 ≤ D := by unfold D; omega
  have frac : (129 : ℝ) ≤ ρ*D := by
    have := (div_lt_iff₀ hr).mp hd
    unfold D
    push_cast
    linarith
  refine ⟨D,by omega,?_⟩
  intro m le
  have lp : 0 < m/D := Nat.div_pos le (by omega)
  have lower := Nat.mul_div_le m D
  have s := Nat.mul_le_mul_right (m/D) big
  have high := (Nat.div_lt_iff_lt_mul (by omega : 0 < D)).mp (Nat.lt_succ_self (m/D))
  refine ⟨lp,by omega,?_,?_⟩
  · have a : ((128*(m/D)+1 : ℕ) : ℝ) ≤ 129*↑(m/D : ℕ) := by
      exact_mod_cast (show 128*(m/D)+1 ≤ 129*(m/D) by omega)
    apply a.trans
    apply (mul_le_mul_of_nonneg_right frac (Nat.cast_nonneg (m/D))).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show D*(m/D) ≤ 5*m by omega)) hr.le
  · calc
      _ ≤ (m/D+1)*D := high.le
      _ ≤ (2*(m/D))*D := Nat.mul_le_mul_right D (by omega)
      _ = 2*D*(m/D) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- Pure tripling estimate at any exponent strictly between one and
two. Neither a bound on the top digits nor any sign assumption is
needed. The constants are independent of all carries. -/
theorem interior_count {β : ℝ} (hb : 0 < β) (hb1 : β < 1) :
    ∃ (M : ℕ) (c : ℝ), 0 < c ∧ ∀ (m : ℕ) (x : ℕ → ℤ), M ≤ m →
      (∀ i < 2*m, TripleStep (x i) (x (i+1))) → Mark (x (2*m)) (4*m) →
      c * mass β m ≤ (census x 1 (6*m) (m+1) : ℝ) := by
  obtain ⟨ρ,a,hr,ha,count⟩ := trajectory_count hb hb1 (by norm_num : (0 : ℝ) < 1/512)
  obtain ⟨b,hb',lead⟩ := leading_count hb hb1
  obtain ⟨D,big,scale⟩ := choose_scale hr
  -- The long-gap argument works at a smaller scale. Pay its change of scale here so
  -- that both branches give the same constant.
  let R : ℝ := ((2*D : ℕ) : ℝ)^β * (2*D : ℕ)
  have dp : 0 < D := by omega
  have rp : 0 < R := by unfold R; positivity
  refine ⟨D,min a (b/R),by positivity,?_⟩
  intro m x size step last
  let L := m/D
  let g := 128*L+1
  obtain ⟨lp,room,edge,cmp⟩ := scale m size
  have mp : 3 ≤ m := by omega
  have nonneg : 0 ≤ mass β m := by unfold mass; positivity
  -- When every gap is short the marks already span enough of the strip for the
  -- trajectory estimate.
  by_cases short : ∀ i ≤ m/2, ShortGaps (x i) m g
  · have area := count (5*m) (m/2) 1 (5*m) g g x (fun _ => m/2)
      (by omega) (by omega) edge (fun i h => step i (by omega))
      (fun i h => short_span room (seed mp step last (by omega)) (short i h))
      (short_area mp)
    have mono : mass β m ≤ mass β (5*m) := by
      have le : (m : ℝ) ≤ ↑(5*m : ℕ) := by exact_mod_cast (show m ≤ 5*m by omega)
      exact mul_le_mul (Real.rpow_le_rpow (by positivity) le hb.le) le
        (by positivity) (by positivity)
    exact (mul_le_mul (min_le_left _ _) mono nonneg ha.le).trans (area.trans
      (Nat.cast_le.mpr (census_mono le_rfl (by omega) (by omega))))
  · unfold ShortGaps at short
    push Not at short
    obtain ⟨t,ht,j,hj,mj,flat⟩ := short
    -- A long constant stretch instead gives room to copy a leading word. Translate
    -- its cuts back to their original columns before comparing counts.
    obtain ⟨y,one,s,send⟩ := long_copy (T := 64*L) (by unfold g; omega : 0 < g) mj flat
      (fun i hi => step _ (by unfold L at *; omega))
    have copy := census_shift (b := j-1) (t := t) (H := g) (T := 64*L+1)
      (h := 6*m) (s := m+1) (x := x) (y := y) (by unfold L; omega)
      (by unfold g L; omega) (fun i _ => send i)
    apply le_trans _ ((lead L y lp one s).trans (Nat.cast_le.mpr copy))
    apply (mul_le_mul_of_nonneg_right (min_le_right a (b/R)) nonneg).trans
    rw [div_mul_eq_mul_div, div_le_iff₀ rp]
    have bound : mass β m ≤ R * mass β (128*L) := mass_compare hb cmp
    exact (mul_le_mul_of_nonneg_left bound hb'.le).trans (le_of_eq (by ring))

end Collatz.Triples
