module

public import Collatz.ClockMass
public import Collatz.CellIntegral
public import Collatz.SideCosts
import Mathlib.Tactic.Linarith

/-! Moments of the ordinary clock under the quarter-gap source. At each
positive ternary precision, the scaled clock mass is a finite-level density
with respect to uniform units. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords StationaryWords.Quarter StationaryWords.High
open MeasureTheory Information Finset Filter

/-- The probability for clock `s` and the observed trits, expressed as a
density relative to uniform unit cylinders. -/
def clockProfile (l s : ℕ) (x : TernaryUnit) := clockMass s l (x.val l) * unitScale l

/-- Every gap contains at least its final odd tick. -/
private theorem time_length (l : ℕ) (w : Word l) : l ≤ time w := by
  induction l with
  | zero => omega
  | succ l ih =>
    obtain ⟨g,u⟩ := w
    rw [time_head]
    have h := ih u
    omega

/-- A clock shorter than the number of completed gaps has zero mass. -/
theorem clock_short {s l : ℕ} (h : s < l) (z : ℕ) : clockMass s l z = 0 := by
  unfold clockMass Sample.weight ObservedEntropy.dist
  rw [← tsum_zero (α := ℝ) (β := Word l)]
  apply tsum_congr
  intro w
  have t := time_length l w
  simp only [Prod.mk.injEq]
  have ne : time w ≠ s := by omega
  simp [ne]

/-- No positive-length gap word can produce a nonunit trit residue. -/
private theorem clock_nonunit (s n z : ℕ) (hz : z%3 = 0) :
    clockMass s (n+1) z = 0 := by
  have ne (u : Word (n+1)) : digits (n+1) u ≠ (z : ZMod (3^(n+1))) := by
    intro h
    have e : Quarter.value u ≡ z [MOD 3^(n+1)] :=
      (ZMod.natCast_eq_natCast_iff ..).mp ((ZMod.natCast_zmod_val _).trans h)
    exact Quarter.unit_value u (Eq.trans (e.of_dvd (dvd_pow_self _ (by omega))) hz)
  simp [clockMass, Sample.weight, ObservedEntropy.dist, ne]

/-- Summing the joint clock-and-residue distribution over its finite
canonical residues recovers the marginal distribution of the clock. -/
private theorem sum_clock (l s : ℕ) :
    (∑ z ∈ range (3^l), clockMass s l z) = (source.sample l).weight time s := by
  classical
  unfold clockMass Sample.weight ObservedEntropy.dist
  have sm (z : ℕ) : Summable (fun w : Word l =>
      if (time w,digits l w) = (s,(z : ZMod (3^l))) then (source.sample l).p w else 0) :=
    (ObservedEntropy.fiber (fun v : Word l => (time v,digits l v))
      (source.sample l).total.summable (s,(z : ZMod (3^l)))).summable
  rw [← Summable.tsum_finsetSum (fun z _ => sm z)]
  apply tsum_congr
  intro w
  by_cases h : time w = s
  · simp only [Prod.mk.injEq, h, true_and, ↓reduceIte]
    rw [sum_eq_single (digits l w).val]
    · simp
    · intro z hz hne
      have nz : digits l w ≠ (z : ZMod (3^l)) := by
        intro eq
        have e := congrArg ZMod.val eq
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hz)] at e
        exact hne e.symm
      simp [nz]
    · intro absent
      exact (absent (mem_range.mpr (ZMod.val_lt _))).elim
  · simp [h]

/-- The mean profile is exactly the quarter-source clock probability. -/
theorem clock_mean {l s : ℕ} (hl : 1 ≤ l) :
    (∫ x, clockProfile l s x ∂uniformUnits) = (source.sample l).weight time s := by
  unfold clockProfile
  rw [uniform_level hl (fun z => clockMass s l z * unitScale l) ?_]
  · rw [← sum_mul, mul_div_cancel_right₀ _ (ne_of_gt (scale_pos l)), sum_clock]
  · intro z hz
    cases l with
    | zero => omega
    | succ n => simp [clock_nonunit s n z hz]

/-- The clock marginal sums to one. -/
theorem clock_average {l : ℕ} (hl : 1 ≤ l) :
    HasSum (fun s : ℕ => ∫ x, clockProfile l s x ∂uniformUnits) 1 := by
  exact ((source.sample l).weights time).congr_fun (fun s => clock_mean (s := s) hl)

/-- The second moment of one geometric waiting time is 28. -/
private theorem gap_second : HasSum (fun i => gap i * ((i:ℝ)+1)^2) 28 := by
  have t2 := (hasSum_sq_mul_geometric_of_norm_lt_one
    (show ‖(3/4:ℝ)‖ < 1 by norm_num)).mul_left (1/4:ℝ)
  have t1 := (hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖(3/4:ℝ)‖ < 1 by norm_num)).mul_left (1/2:ℝ)
  have all := (t2.add t1).add gap_sum
  have value : (1/4:ℝ)*((3/4)*(1+3/4)/(1-3/4)^3) +
      (1/2)*((3/4)/(1-3/4)^2) + 1 = 28 := by norm_num
  rw [value] at all
  apply all.congr_fun
  intro i
  unfold gap
  ring

/-- The uncentered second moment of the sum of independent gap times. -/
private theorem word_second (l : ℕ) :
    HasSum (fun w : Word l => law (Word.list l w) * (Word.ticks l w)^2)
      (16*(l:ℝ)^2 + 12*l) := by
  induction l with
  | zero =>
    simp [Word.list,Word.ticks,law]
  | succ l ih =>
    let P (u : Word l) := law (Word.list l u)
    let T (u : Word l) := Word.ticks l u
    have mass : HasSum P 1 := Word.total (stationary Quarter.member) l
    have first : HasSum (fun u => P u * T u) (4*l) := by
      have h := Word.total_cost Quarter.member l
      rw [Quarter.mean_four] at h
      convert h using 1; ring
    have second : HasSum (fun u => P u * (T u)^2) (16*(l:ℝ)^2+12*l) := ih
    let F (i : ℕ) (u : Word l) := gap i * P u * (((i:ℝ)+1)+T u)^2
    have row (i : ℕ) : HasSum (F i)
        (gap i * ((16*(l:ℝ)^2+12*l) + 2*((i:ℝ)+1)*(4*l) + ((i:ℝ)+1)^2)) := by
      have h := ((second.add (first.mul_left (2*((i:ℝ)+1)))).add
        (mass.mul_left (((i:ℝ)+1)^2))).mul_left (gap i)
      convert h using 1
      · funext u
        dsimp [F]
        ring
      · ring
    have total : HasSum (fun i : ℕ => gap i * ((16*(l:ℝ)^2+12*l) +
        2*((i:ℝ)+1)*(4*l) + ((i:ℝ)+1)^2))
        (16*((l+1:ℕ):ℝ)^2+12*((l+1:ℕ):ℝ)) := by
      have h1 : HasSum (fun i : ℕ => gap i * ((i:ℝ)+1)) 4 := Quarter.gap_mean
      have h := (((gap_sum.mul_right (16*(l:ℝ)^2+12*l)).add
        (h1.mul_right (2*(4*(l:ℝ))))).add gap_second)
      convert h using 1
      · funext i; ring
      · push_cast; ring
    have all : HasSum (fun w : ℕ × Word l => F w.1 w.2)
        (16*((l+1:ℕ):ℝ)^2+12*((l+1:ℕ):ℝ)) := by
      apply StationaryWords.sum_rows (fun w => ?_) row total
      dsimp [F,P]
      exact mul_nonneg (mul_nonneg (by unfold gap; positivity)
        (Quarter.positive _).le) (sq_nonneg _)
    apply all.congr_fun
    rintro ⟨i,u⟩
    change law (i::Word.list l u) * (((i:ℝ)+1)+Word.ticks l u)^2 = F i u
    simp only [law,List.map_cons,List.prod_cons]
    rfl

/-- Regroup the second moment by the elapsed clock without losing any mass. -/
private theorem clock_second (l : ℕ) :
    HasSum (fun s : ℕ => (source.sample l).weight time s * (s:ℝ)^2)
      (16*(l:ℝ)^2+12*l) := by
  let P (w : Word l) := law (Word.list l w)
  let F (z : ℕ × Word l) := (if time z.2 = z.1 then P z.2 else 0) * (z.1:ℝ)^2
  have joint : HasSum F (16*(l:ℝ)^2+12*l) := by
    apply StationaryWords.sum_cols _ _ (word_second l)
    · intro z
      exact mul_nonneg (by dsimp [P]; split <;> simp [(Quarter.positive _).le]) (sq_nonneg _)
    · intro w
      apply (hasSum_ite_eq' (time w) (P w * (Word.ticks l w)^2)).congr_fun
      intro i
      by_cases e : time w = i
      · subst i
        simp [F,High.time_cast]
      · simp [F,e]
  have rows (s : ℕ) : HasSum (fun w : Word l => F (s,w))
      ((source.sample l).weight time s * (s:ℝ)^2) := by
    have h := (ObservedEntropy.fiber time (source.sample l).total.summable s).mul_right ((s:ℝ)^2)
    exact h.congr_fun (fun w => rfl)
  exact joint.prod_fiberwise rows

/-- The variance of the number of ticks needed for `l` quarter-law gaps is
`12*l`. Grouping by clock value preserves this exact second moment. -/
theorem clock_variance {l : ℕ} (hl : 1 ≤ l) :
    HasSum (fun s : ℕ => (∫ x, clockProfile l s x ∂uniformUnits) *
      ((s:ℝ) - 4*l)^2) (12*l:ℝ) := by
  have m1 : HasSum (fun s : ℕ => (source.sample l).weight time s * (s:ℝ))
      (4*l:ℝ) := by
    have h := High.clock_mean Quarter.member l
    rw [Quarter.mean_four] at h
    convert h using 1
    · funext s
      rfl
    · ring
  have m0 := (source.sample l).weights time
  have m2 := clock_second l
  have h := (m2.sub (m1.mul_left (8*l:ℝ))).add (m0.mul_left (16*(l:ℝ)^2))
  have value : (16*(l:ℝ)^2+12*l) - 8*l*(4*l) + 16*(l:ℝ)^2*1 = 12*l := by ring
  rw [value] at h
  apply h.congr_fun
  intro s
  rw [clock_mean (s := s) hl]
  ring

end Collatz.InverseTree
