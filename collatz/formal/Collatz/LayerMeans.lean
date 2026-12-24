module

public import Collatz.LayerPressure
public import Collatz.PathFamilies
public import Collatz.PathSums
public import Collatz.CyclicFrequency
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Test every sufficiently large subset in each layer of fixed odd
count. This gives separate control of upward and downward deviations
even when their contributions to the mean would cancel. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords Filter Real Finset

/-- All subsets of a layer of rate at least r−η pass the test. The gap
η and the threshold are uniform in the layer and the initial root. -/
def OnLarge (D : Tilt) (r : ℝ) (P : ℕ → Finset (List Bool) → Prop) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ k : ℕ in atTop, ∀ z m : ℕ, z%3 ≠ 0 → m ≤ k →
    ∀ s ⊆ paths k z, (∀ b ∈ s, b.count true = m) →
      exp ((r-η)*k) ≤ pathMass D.w s → P k s

/-- Two tests can be required simultaneously by taking the smaller loss. -/
theorem OnLarge.combine {D : Tilt} {r : ℝ} {P Q R : ℕ → Finset (List Bool) → Prop}
    (a : OnLarge D r P) (b : OnLarge D r Q)
    (step : ∀ᶠ k : ℕ in atTop, ∀ s, P k s → Q k s → R k s) : OnLarge D r R := by
  obtain ⟨d,hd,h⟩ := a
  obtain ⟨e,he,g⟩ := b
  refine ⟨min d e,lt_min hd he,?_⟩
  filter_upwards [h,g,step] with k hk gk sk z m hz mk s hs hc big
  apply sk
  · apply hk z m hz mk s hs hc
    exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (min_le_left d e) r) (Nat.cast_nonneg k))).trans big
  apply gk z m hz mk s hs hc
  exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (min_le_right d e) r) (Nat.cast_nonneg k))).trans big

/-- The arithmetic mean on a layer can use ordinary counting, since
each path contributes the same weight. -/
theorem layer_mass {m : ℕ} {s : Finset (List Bool)} (w : ℝ)
    (hc : ∀ b ∈ s, b.count true = m) :
    pathMass w s = w^m * (Fintype.card ↥s : ℝ) := by
  unfold pathMass
  rw [sum_congr rfl (g := fun _ => w^m) (fun b hb => by rw [hc b hb]),
    sum_const,nsmul_eq_mul,Fintype.card_coe,mul_comm]

/-- Number of overlapping occurrences, summed over the chosen leaves. -/
def hitSum (u : List Bool) (s : Finset (List Bool)) : ℝ :=
  ∑ b ∈ s, (hits u b : ℝ)

/-- Moving from a cyclic gap sample to a finite path costs at most one
extra endpoint beyond the length of the gap pattern. -/
theorem edge_loss {s : Finset (List Bool)} [Nonempty ↥s] {m : ℕ} [NeZero m]
    (U : ↥s → Word m) (u : List ℕ)
    (encode : ∀ j : ↥s, ∃ n : ℕ, j.val = gapBits (Word.list m (U j)) ++ List.replicate n false) :
    |hitSum (true::gapBits u) s - s.card*(m*CyclicSample.law U u)| ≤
      s.card * ((u.length:ℝ)+1) := by
  let f (j : ↥s) := (CyclicSample.starts u (Word.list m (U j)) : ℝ)
  have shifts : |∑ j : ↥s, f j - s.card*(m*CyclicSample.law U u)| ≤
      (s.card:ℝ)*u.length := by
    simpa only [Fintype.card_coe,mul_assoc] using CyclicSample.starts_bound U u
  have move : |hitSum (true::gapBits u) s - ∑ j : ↥s, f j| ≤ (s.card:ℝ) := by
    unfold hitSum
    rw [← sum_coe_sort,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : ↥s, (1:ℝ) := by
        apply sum_le_sum
        intro j _
        obtain ⟨n,eq⟩ := encode j
        have h := anchored_hits u (Word.list m (U j)) n
        simp only [f,CyclicSample.starts,← hits_sum,eq,abs_sub_le_iff,sub_le_iff_le_add]
        constructor <;> rw [add_comm] <;> exact_mod_cast (by omega)
      _ = (s.card:ℝ) := by simp
  exact (abs_sub_le _ _ _).trans ((add_le_add move shifts).trans (by ring_nf; exact le_rfl))

/-- A near-maximal layer has the predicted mean number of occurrences
of each anchored pattern. A rate above the pressure is impossible. -/
theorem anchored_mean (D : Tilt) {r ε : ℝ} (hr : D.t ≤ r) (u : List ℕ) (he : 0 < ε) :
    OnLarge D r (fun k s => r = D.t ∧
      |hitSum (true::gapBits u) s - s.card*(k*(D.p*D.law u))| ≤ s.card*(ε*k)) := by
  obtain ⟨η,pos,small,ok⟩ := D.large_layer hr u (half_pos he)
  have late : Tendsto (fun k : ℕ => ε/2*k) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos he)
  refine ⟨η,pos,?_⟩
  filter_upwards [ok,eventually_gt_atTop 0,late.eventually (eventually_ge_atTop
    ((u.length:ℝ)+1))] with k test hk big z m hz mk s hs hc size
  obtain ⟨U,inj,limit,same,encode⟩ := family_paths hz hs hc
  rw [layer_mass D.w hc] at size
  have large := (one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr small)
    (Nat.cast_pos.mpr hk))).trans_le size
  have ne : Nonempty ↥s := Fintype.card_pos_iff.mp (Nat.cast_pos.mp
    (pos_of_mul_pos_right (zero_lt_one.trans large) (pow_pos D.pos m).le))
  have inst : NeZero m := by
    constructor
    intro eq
    subst m
    have low : Fintype.card ↥s ≤ 1 :=
      Fintype.card_le_one_iff.mpr (fun x y => inj (Subsingleton.elim (α := Unit) (U x) (U y)))
    rw [pow_zero,one_mul] at large
    exact large.not_ge (by exact_mod_cast low)
  obtain ⟨eq,near⟩ := test m mk ↥s U limit inj same size
  have e := mul_le_mul_of_nonneg_left near (Nat.cast_nonneg (α := ℝ) s.card)
  conv_lhs at e => rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s.card),← abs_mul,mul_sub]
  refine ⟨eq,(abs_sub_le _ _ _).trans ((add_le_add (edge_loss U u encode) e).trans ?_)⟩
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end Collatz.InverseTree
