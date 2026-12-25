import Profile.Rate

/-!
# From a signed trit to a whole block

The unpruned weight on a length-n word is 3 to the number of successes
if its endpoint is integral, and zero otherwise. The Bernoulli factors
then make all integral words equally heavy. We compare this weight with
the one at the preceding block boundary.

It would be too expensive to sum over all possible histories. Instead
we take one arbitrary test on histories, telescope *inside* the signed
average, and charge only the n possible trit positions. The test can be
chosen after the depth and the root. This is the source of the norm
bound used for coupling.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open MathFind.Bridge MathFind.Raw Finset Real

/-- A test on length-n words may use the cumulative counts at all complete
d-blocks. Its values on words of other lengths have no mathematical role. -/
structure Reads (d n : ℕ) (Z : Word → ℝ) : Prop where
  bound : ∀ w : Word, w.length = n → |Z w| ≤ 1
  same : ∀ u v : Word, u.length = n → v.length = n → visible d n u v → Z u = Z v

/-- The arithmetic weight, before requiring the terminal label to be a unit. -/
def raw (x : ℤ) (w : Word) : ℝ :=
  if hit (ones w) x w then (3:ℝ)^(ones w) else 0

/-- At precision j we cannot have read more digits than the number of
successes. Freezing the precision there makes the telescope a fixed length. -/
private def stopped (x : ℤ) (w : Word) (j : ℕ) : ℝ :=
  let n := min j (ones w)
  if hit n x w then (3:ℝ)^n else 0

/-- The j-th difference becomes zero as soon as the word runs out of ones. -/
private theorem difference (j : ℕ) (x : ℤ) (w : Word) :
    score j x w = stopped x w (j+1) - stopped x w j := by
  by_cases h : j < ones w
  · simp only [score, h, ↓reduceIte, stopped, min_eq_left (show j+1 ≤ ones w from h), min_eq_left h.le]
  · simp only [score, h, ↓reduceIte, stopped,
      min_eq_right (not_lt.mp h), min_eq_right (by omega : ones w ≤ j+1), sub_self]

/-- At the last digit raw is recovered. At precision zero every word
passes. This includes the empty word and words with no odd inverse. -/
theorem sum_scores (x : ℤ) (w : Word) {n : ℕ} (hn : w.length ≤ n) :
    ∑ j ∈ range n, score j x w = raw x w - 1 := by
  simp_rw [difference]
  -- Both boundary terms are explicit because freezing at the last success
  -- removes the random upper index.
  rw [sum_range_sub]
  simp [stopped, min_eq_right ((High.ones_le_length w).trans hn), raw]

/-- Remove the scores already revealed at the preceding boundary. Once
the relevant success has occurred, appending more bits cannot change it. -/
private theorem new_score (x : ℤ) (w : Word) (j d h : ℕ) :
    flag d j h x w = score j x w - score j x (w.take (h*d)) := by
  unfold flag
  split
  next hh => simp [score,not_lt.mpr hh]
  next hh =>
    have he := score_append j x (w.take (h*d)) (w.drop (h*d)) (by omega)
    rw [List.take_append_drop] at he
    rw [he, sub_self]

/-- A pointwise identity, before estimating any error. Both sums can
use the longer word length because all unused scores are zero. -/
theorem block_difference (x : ℤ) (w : Word) (d h : ℕ) :
    ∑ j ∈ range w.length, flag d j h x w = raw x w - raw x (w.take (h*d)) := by
  simp_rw [new_score]
  rw [sum_sub_distrib, sum_scores _ _ le_rfl,
    sum_scores _ _ (by simp), sub_sub_sub_cancel_right]

/-- The unpruned expectation with an arbitrary observable on words. -/
def full (k : ℕ) (x : ℤ) (G : Word → ℝ) : ℝ :=
  avg k (fun w => G w * raw x w)

/-- One increment compares the true extended history with a fresh block
of independent trials appended to the *unpruned* earlier measure. -/
def BlockBound (d : ℕ) (B c : ℝ) : Prop :=
  ∀ h : ℕ, ∀ x : ℤ, ∀ G : Word → ℝ, Reads d (h*d+d) G →
    |full (h*d+d) x G - full (h*d) x (fun u => avg d (fun v => G (u++v)))| ≤
      B * rate c (h*d)

/-- Factor out the prefix weight, leaving the full new block in the test. -/
private theorem fresh (k d : ℕ) (x : ℤ) (G : Word → ℝ) :
    full k x (fun u => avg d (fun v => G (u++v))) =
      avg (k+d) (fun w => G w * raw x (w.take k)) := by
  unfold full
  rw [avg_cat]
  apply avg_eqOn
  intro u hu
  simp only [← hu, List.take_left]
  rw [mul_comm, ← avg_mul]
  exact avg_eqOn _ fun v _ => mul_comm _ _

/-- Exact expansion of the signed discrepancy. Later we take absolute
values separately for each trit, after averaging over all words. -/
theorem block_expansion (d h : ℕ) (x : ℤ) (G : Word → ℝ) :
    full (h*d+d) x G - full (h*d) x (fun u => avg d (fun v => G (u++v))) =
    ∑ j ∈ range (h*d+d), avg (h*d+d) (fun w => G w * flag d j h x w) := by
  rw [fresh, full, ← avg_sub, ← avg_sum _ _ (fun j w => G w * flag d j h x w)]
  apply avg_eqOn
  intro w hw
  rw [← mul_sub, ← mul_sum, ← hw, block_difference]

/-- The signed estimate expects a globally bounded function invariant
even on words of the wrong length. Extend the test by reading its prefix
and padding by zeros when the prefix is too short. -/
private theorem extend_test {d n : ℕ} {G : Word → ℝ} (hg : Reads d n G) :
    ∃ Z : Word → ℝ, (∀ w, |Z w| ≤ 1) ∧
      (∀ a b, visible d n a b → Z a = Z b) ∧ (∀ w : Word, w.length = n → Z w = G w) := by
  -- Pad short words by zeros. A short word can have the same visible
  -- counts as a full word, so simply discarding it would break invariance.
  -- The imported estimate asks for a test on all words. Extend by truncation or
  -- zero padding, which preserves every count inspected up to n.
  let pad := fun w : Word => (w.take n) ++ List.replicate (n - w.length) false
  have hp (w : Word) : (pad w).length = n := by
    simp only [pad, List.length_append, List.length_take, List.length_replicate]
    omega
  have hz (i : ℕ) : ones (List.replicate i false) = 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [List.replicate_succ, ones, ih]
  have hv (w : Word) : visible d n (pad w) w := by
    intro i hi _
    unfold pad
    rw [List.take_append, ones_append, List.take_replicate, hz, add_zero, List.take_take,
      min_eq_left hi]
  refine ⟨fun w => G (pad w), fun w => hg.bound _ (hp w), ?_, ?_⟩
  · intro a b hab
    apply hg.same _ _ (hp a) (hp b)
    intro i hi hdi
    rw [hv a i hi hdi, hv b i hi hdi, hab i hi hdi]
  · intro w hw
    exact hg.same _ _ (hp w) hw (hv w)

/-- The trit index only enlarges the logarithm. Thus every summand
can be bounded at the end of the block, before paying for their number. -/
private theorem drop_trit {c : ℝ} (hc : 0 < c) (d j h : ℕ) :
    decay d c (j,h) ≤ rate c (h*d+d) := by
  have hl : log (2 + ((h*d+d:ℕ):ℝ)) ≤ sizeLog d j h := by
    unfold sizeLog
    rw [add_mul, one_mul]
    exact log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) (j+2)])
  have hn := log_nonneg (show 1 ≤ 2+((h*d+d:ℕ):ℝ) by
    linarith [Nat.cast_nonneg (α:=ℝ) (h*d+d)])
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by dsimp; nlinarith) (by linarith))

/-- The constants precede the root, the number of blocks and the test.
In particular the input may choose the sign independently at each history. -/
theorem blocks {d a : ℕ} (hd : Settings d a) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ BlockBound d B c := by
  obtain ⟨K,c,hK,hc,h⟩ := Marked.signed hd
  refine ⟨K * exp ((1:ℝ)^2/(2*c)), c/2, by positivity, by positivity, ?_⟩
  intro l x G hg
  obtain ⟨Z,hz,hv,he⟩ := extend_test hg
  have term (j : ℕ) :
      |avg (l*d+d) (fun w => G w * flag d j l x w)| ≤ K * rate c (l*d+d) := by
    have e := h j l x Z hz (by rw [Nat.succ_mul]; exact hv)
    rw [Nat.succ_mul] at e
    have hz' : avg (l*d+d) (fun w => G w * flag d j l x w) =
        avg (l*d+d) (fun w => Z w * flag d j l x w) :=
      avg_eqOn _ fun w hw => by rw [he w hw]
    rw [hz']
    exact e.trans (mul_le_mul_of_nonneg_left (drop_trit hc _ _ _) hK.le)
  -- There are at most l*d+d new scores. Pay this factor only after the estimate
  -- for a whole signed history test has been applied.
  rw [block_expansion]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => term j)).trans ?_)
  rw [sum_const, card_range, nsmul_eq_mul, mul_left_comm, mul_assoc]
  have hw := rate_weight hc 1 (l*d+d)
  rw [Nat.cast_one, pow_one] at hw
  apply mul_le_mul_of_nonneg_left _ hK.le
  exact (mul_le_mul_of_nonneg_right (by linarith : ((l*d+d:ℕ):ℝ) ≤ 2+↑(l*d+d))
    (rate_pos _ _).le).trans (hw.trans
      (mul_le_mul_of_nonneg_left (rate_mono (by positivity) (by omega)) (exp_pos _).le))

end Collatz.Profile
