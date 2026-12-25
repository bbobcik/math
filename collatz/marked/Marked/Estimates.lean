import GroupRecovery

/-!
Quantitative estimates for a signed trit difference measured together with
the complete history of block counts.

The proof adapts parts of singletaps, CPrimeOriginal v2.0.0, especially
RawVisible, SignedTransfer and BridgeClose (MIT, see LICENSE-singletaps).
We keep the rate that is hidden by the existential majorant in VisibleBound.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Marked
open MathFind.Bridge MathFind.Raw MathFind.Collision Finset Real Ternary.Cover
open scoped Classical

/-- At scale H the main error is bounded by B times a specific decay.
The finite exceptional bins may depend on the root and on the test. -/
def BinEstimate (d H : ℕ) (ε σ F C B r : ℝ) : Prop :=
  ∀ j h : ℕ, ∀ x : ℤ, ∀ z : Word → ℝ,
    (∀ w : Word, w.length = (h+1)*d → |z w| ≤ 1) →
    (∀ u v : Word, u.length = (h+1)*d → v.length = (h+1)*d →
      visible d ((h+1)*d) u v → z u = z v) →
    ∃ bins : Finset ℕ, (∀ m ∈ bins, (sizeLog d (j-1) h)^2 ≤ C*m) ∧
      |avg ((h+1)*d) (fun w => z w * flag d j h x w)| ≤
        B * MathFind.Bridge.decay d r (j,h) + ∑ m ∈ bins, exp (F*m) * avg ((h+1)*d)
          (fun w => |z w| * mark (σ*m ≤ cover d H ((h+1)*d) ε w))

/-- Keep the phase gap fixed before choosing H. In particular neither the
rate nor the coefficient in the exponential bin weight depends on z. -/
theorem quantitative_bins {d k : ℕ} (hd : Settings d k) :
    ∃ H₀ : ℕ, ∃ σ r : ℝ, 0 < σ ∧ 0 < r ∧ ∀ H ≥ H₀, ∃ B : ℝ, 0 ≤ B ∧
      BinEstimate d H allowance σ (multiplier d) (coefficient d) B r := by
  -- The recovery theorem is the substantial analytic input. Its parameters are
  -- selected before the trit index is known. Allowing the exponential rate to
  -- vary with that index would defeat the summation over blocks.
  obtain ⟨g,hg,hp⟩ := phase_gap hd.pos
  obtain ⟨H₀,σ,hs,hH⟩ := MathFind.Group.recovery hd allowance_pos
    (rebate d g/2) (div_pos (rebate_pos hd.pos hg) (by norm_num))
  refine ⟨H₀, σ/2, rateIndex d g, by positivity, rateIndex_pos hd.pos hg, ?_⟩
  intro H h₀
  obtain ⟨M,K,hM,hB⟩ := hH H h₀
  refine ⟨netPrice d M K, by unfold netPrice; positivity, ?_⟩
  intro j h x z hz hv
  -- Recovery is numbered by the arriving success. A difference
  -- of trit densities j and j+1 is released by success j+1.
  obtain ⟨P,hP,hh⟩ := hB (j+1)
  -- A representative of each count history has the same test value as
  -- every word in its class. Only after grouping can we take its modulus.
  let f := fun c => |z (representative d c)|
  have hf (c) (hc : c ∈ book d (h+1)) : f c ≤ 1 :=
    hz _ ((group_data (representative_mem (book_fits hc))).1.trans (book_width hc))
  obtain ⟨bins,hb,he⟩ := bin_selection hd.pos (twoCases_bound (K:=K) hd hP)
    f (fun _ => abs_nonneg _) hf (fun p ha => sample_bin hd hg hp hs hh ha)
  -- Return from a sum over count classes to the original word experiment. The
  -- upstream identity needs precisely the invariance assumption hv.
  refine ⟨bins,hb,(sample_estimate d j h x z hv).trans ?_⟩
  simp_rw [view_average _ _ _ _ _ _ hv]
  unfold MathFind.Bridge.decay
  rw [neg_mul]
  exact he

/-- The upstream gap estimates need only the weaker, summable version. -/
theorem visible_bound {d H₀ : ℕ} {ε σ F C r : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hb : ∀ H ≥ H₀, ∃ B : ℝ, 0 ≤ B ∧ BinEstimate d H ε σ F C B r) :
    VisibleBound d H₀ ε σ F C := by
  intro H hH
  obtain ⟨B,hB,h⟩ := hb H hH
  exact ⟨fun p => B * MathFind.Bridge.decay d r p, (decay_summable hd hr).mul_left B,
    fun _ => mul_nonneg hB (exp_pos _).le, h⟩

/-- The bins are charged at j−1, whereas the required rate uses j.
The argument of the larger logarithm is at most the square of the
smaller one. This works also at j = 0, where natural subtraction stops. -/
private theorem shift_cost (d j h : ℕ) :
    (sizeLog d j h)^2 ≤ 4 * (sizeLog d (j-1) h)^2 := by
  let a := 2 + ((j+2:ℕ):ℝ) + (((h+1)*d:ℕ):ℝ)
  let b := 2 + ((j-1+2:ℕ):ℝ) + (((h+1)*d:ℕ):ℝ)
  have ha : 1 ≤ a := by
    unfold a
    linarith [Nat.cast_nonneg (α:=ℝ) (j+2), Nat.cast_nonneg (α:=ℝ) ((h+1)*d)]
  have hb : 2 ≤ b := by
    unfold b
    linarith [Nat.cast_nonneg (α:=ℝ) (j-1+2), Nat.cast_nonneg (α:=ℝ) ((h+1)*d)]
  have hab : a ≤ b+1 := by
    have hj : ((j+2:ℕ):ℝ) ≤ ((j-1+2:ℕ):ℝ) + 1 := by
      exact_mod_cast (show j+2 ≤ j-1+2+1 by omega)
    unfold a b
    linarith
  -- Both logarithms are nonnegative. Replace the additive
  -- displacement by a square before taking the logarithm.
  have ht := log_le_log (by linarith : 0 < a) (show a ≤ b^2 by nlinarith)
  rw [Real.log_pow] at ht
  norm_num at ht
  change (log a)^2 ≤ 4*(log b)^2
  nlinarith [log_nonneg ha]

/-- Away from the close event, multiply the visible test by the event
indicator *before* using cancellation. Each remaining bin then costs at
most twice exp(−m) by the comparison between the first and last scales. -/
theorem outside {d j h L : ℕ} {H : ℕ → ℕ} {ε δ σ F C B r : ℝ}
    (he : 4*ε ≤ c₀/4) (hd : 0 < δ) (hl : 0 < L)
    (hL : F+1 < c₀/2*σ*(1+δ)^L) (hs : 0 < σ) (hC : 0 < C)
    (hb : BinEstimate d (H L) ε σ F C B r) (x : ℤ)
    (z : Word → ℝ) (hz : ∀ w, |z w| ≤ 1)
    (hv : ∀ a b, visible d ((h+1)*d) a b → z a = z b) :
    let E := closeEvent d ((h+1)*d) H L ε δ (cutoff d j h σ (4*C))
    |avg ((h+1)*d) (fun w => z w * mark (¬E w) * flag d j h x w)| ≤
      B * MathFind.Bridge.decay d r (j,h) +
        geoCost * MathFind.Bridge.decay d (1/(2*(4*C))) (j,h) := by
  let N := (h+1)*d
  let u := cutoff d j h σ (4*C)
  let E := closeEvent d N H L ε δ u
  let f := fun w => z w * mark (¬E w)
  have hf (w : Word) (_ : w.length = N) : |f w| ≤ 1 := by
    by_cases hw : E w <;> simp [f,mark,hw,hz w]
  -- The exceptional event itself is visible on the same grid. This is the step
  -- that would fail for a mark recording individual bit positions.
  have hm (a b : Word) (_ : a.length = N) (_ : b.length = N)
      (ha : visible d N a b) : f a = f b := by
    unfold f E
    rw [hv a b ha, closeEvent_visible ha H L ε δ u]
  obtain ⟨bins,ht,hb'⟩ := hb j h x f hf hm
  have hc : 0 < 4*C := by positivity
  have ht' (m) (hm : m ∈ bins) : (sizeLog d j h)^2 ≤ 4*C*m := by
    rw [mul_assoc]
    exact (shift_cost d j h).trans (mul_le_mul_of_nonneg_left (ht m hm) (by norm_num))
  refine hb'.trans (add_le_add_right (le_trans ?_ (bins_decay bins hc ht')) _)
  apply sum_le_sum
  intro m hm
  -- A large bin at the last scale forces a cost above the cutoff u. Its
  -- intersection with the complement of E is then charged at the first scale.
  have hu : u ≤ σ*m := by
    unfold u cutoff
    rw [div_le_iff₀ hc]
    linarith only [mul_le_mul_of_nonneg_left (ht' m hm) hs.le]
  refine le_trans ?_ (fee_bound c₀_pos he hd hl hL
    (probability_verified d (H 0) N ε) m hu)
  -- On E the restricted test is zero. Off E the factor |z|
  -- can be dropped because we have already used the signed estimate.
  unfold MathFind.Bridge.fee
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply avg_mono
  intro w
  change |f w| * mark (σ*m ≤ cover d (H L) N ε w) ≤
    mark (¬E w ∧ σ*m ≤ cover d (H L) N ε w)
  by_cases hw : E w <;> by_cases hw' : σ*m ≤ cover d (H L) N ε w <;>
    simp [f,mark,hw,hw',hz w]

/-- On the close event the deterministic list bound already pays for
the absolute value. No measurability restriction on z is needed here. -/
theorem inside {d j h L : ℕ} {x : ℤ} {H : ℕ → ℕ} {K : ℕ → ℝ} {ε δ A : ℝ}
    (ha : A*δ ≤ c₀/8) (he : 4*ε ≤ c₀/4) (hk : ∀ i, 0 < K i)
    (hh : StrictMono H) (hr : ∀ i, log (K i) / (H (i+1) : ℝ) ≤ c₀/8)
    (hg : GapInput d j h x H L K ε δ c₀ A) (u : ℝ)
    (z : Word → ℝ) (hz : ∀ w, |z w| ≤ 1) :
    |avg ((h+1)*d) (fun w =>
        z w * mark (closeEvent d ((h+1)*d) H L ε δ u w) * flag d j h x w)| ≤
      (∑ i ∈ range L, 4*K i) * exp (-(c₀/2) * u) := by
  refine (avg_abs _ _).trans ?_
  have hn (w : Word) (i : ℕ) : 0 ≤ portion d j h x H ε δ u i w :=
    mul_nonneg (mark_nonneg _) (abs_nonneg _)
  -- Choose a witness only for this word. Summing the nonnegative portions over
  -- all scales avoids a uniform choice of the witness index.
  have hm (w : Word) :
      |z w * mark (closeEvent d ((h+1)*d) H L ε δ u w) * flag d j h x w| ≤
        ∑ i ∈ range L, portion d j h x H ε δ u i w := by
    by_cases ht : closeEvent d ((h+1)*d) H L ε δ u w
    · obtain ⟨i,hi,xs,hx,_,hu,hgaps⟩ := event_witness (ok := bad d w) (ε := ε)
        (a := 0) (b := (h+1)*d) (δ := δ) (u := u) (L := L)
        hh.monotone (Nat.zero_le _) ht
      have hw : ∃ ys, fixedGap d ((h+1)*d) H ε δ i ys w ∧ u ≤ covered ys :=
        ⟨xs,⟨hx,hgaps⟩,hu⟩
      refine le_trans ?_ (single_le_sum (fun i _ => hn w i) (mem_range.mpr hi))
      simpa [portion,mark,ht,hw,abs_mul] using
        mul_le_mul_of_nonneg_right (hz w) (abs_nonneg (flag d j h x w))
    · simp [mark,ht]
      exact sum_nonneg fun i _ => hn w i
  -- The test has disappeared from the majorant. The unmarked payment estimate
  -- now applies to each of the finitely many portions.
  refine (avg_mono _ hm).trans ?_
  rw [avg_sum _ _ (portion d j h x H ε δ u),sum_mul]
  exact sum_le_sum fun i hi => portion_pay c₀_pos ha he hk hh hr hg u i (mem_range.mp hi)

end Collatz.Marked
