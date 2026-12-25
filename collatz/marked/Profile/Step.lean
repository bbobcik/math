import Profile.Residue

/-!
# The one-tick histogram estimate

First remove the restriction on the depth by reading the short remainder
at the *beginning*. The test in this file sees only the total number of
ones, so a fixed prefix simply translates its argument.

Next work in the unpruned tree. A last odd step is possible in one
residue class modulo three. The trit estimate therefore controls the
difference between that step and a fresh Bernoulli trial. Comparing
pruned and unpruned histograms at both depths finishes the proof.
There is no assertion about the next bit given a particular path.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open MathFind.Bridge

/-- A test on an odd count. Values outside the support can be arbitrary
within the same bound. In particular signs can be chosen independently. -/
def Test (Z : ℕ → ℝ) : Prop := ∀ i, |Z i| ≤ 1

/-- A bounded final-count test is visible when k is a block boundary. -/
theorem Test.reads {Z : ℕ → ℝ} (hz : Test Z) {d k : ℕ} (hk : d ∣ k) :
    Reads d k (fun w => Z (ones w)) :=
  ⟨fun _ _ => hz _, fun _ _ hu hv h => congrArg Z (visible_ones h hu hv hk)⟩

/-- Applying the one-trial kernel to a test is dual to convolving a
histogram with the two masses 3/4 at zero and 1/4 at one. -/
def next (Z : ℕ → ℝ) (i : ℕ) : ℝ := q * Z i + 1/4 * Z (i+1)

/-- The weighted average of two bounded values is still bounded. -/
theorem Test.next {Z : ℕ → ℝ} (hz : Test Z) : Test (Profile.next Z) := by
  intro i
  rw [Profile.next, q]
  have h := abs_le.mp (hz i)
  have h' := abs_le.mp (hz (i+1))
  exact abs_le.mpr (by constructor <;> linarith)

/-- Weighted sum for the actual pruned level, before normalization.
Thus the histogram itself is recovered by the singleton tests. -/
def hist (k : ℕ) (x : ℤ) (Z : ℕ → ℝ) : ℝ := pruned k x (fun w => Z (ones w))

/-- The analogous count sum allowing a multiple of three as endpoint. -/
def allHist (k : ℕ) (x : ℤ) (Z : ℕ → ℝ) : ℝ := full k x (fun w => Z (ones w))

/-- At each extra initial tick there are at most two branches, both
weighted by q < 1. We can afford the cruder factor two because r will
stay below the fixed block length. -/
private theorem short_prefix {F : ℤ → ℝ} {k : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x : ℤ, ∀ Z : ℕ → ℝ, Test Z → |observe k x (fun w => Z (ones w)) F| ≤ a)
    (r : ℕ) (x : ℤ) (Z : ℕ → ℝ) (hz : Test Z) :
    |observe (r+k) x (fun w => Z (ones w)) F| ≤ 2^r * a := by
  induction r generalizing x Z with
  | zero => simpa only [zero_add,pow_zero,one_mul] using h x Z hz
  | succ r ih =>
    have h₀ := ih (2*x) Z hz
    have h₁ := ih ((2*x-1)/3) (fun i => Z (i+1)) (fun _ => hz _)
    have hpos : 0 ≤ 2^r * a := by positivity
    unfold observe at *
    rw [Nat.succ_add, paths, pow_succ]
    simp only [ones, q]
    split <;> rw [abs_le] <;> constructor <;>
      linarith only [hpos, (abs_le.mp h₀).1, (abs_le.mp h₀).2,
        (abs_le.mp h₁).1, (abs_le.mp h₁).2]

/-- Every depth is a short prefix followed by an integral number of
blocks. The losses caused by the prefix are paid in the constants,
uniformly even when different roots are chosen at different depths. -/
theorem Small.all_depths {d : ℕ} {c : ℝ} {F : ℤ → ℝ}
    (h : Small d c F) (hd : 0 < d) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, ∀ x : ℤ, ∀ Z : ℕ → ℝ, Test Z →
      |observe k x (fun w => Z (ones w)) F| ≤ B * rate (c/2) k := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨2^d * A * Real.exp (c * Real.log (2+(d:ℝ))^2), by positivity, ?_⟩
  intro k x Z hz
  -- Put the remainder r first. This leaves an integral number of whole blocks
  -- after the new root and keeps the suffix test on its original grid.
  let r := k%d
  let n := k/d
  have hr : r ≤ d := (Nat.mod_lt k hd).le
  have he : r+n*d = k := by rw [Nat.mul_comm n d]; exact Nat.mod_add_div k d
  have hp := rate_pos c (n*d)
  have hb := short_prefix (F:=F) (k:=n*d) (mul_nonneg hA.le hp.le)
    (fun y _ ht => h n y _ (ht.reads (dvd_mul_left _ _))) r x Z hz
  rw [← he]
  refine hb.trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hr)
    (mul_le_mul_of_nonneg_left (rate_shift hc d (n*d) r hr) hA.le) (by positivity)
    (by positivity)

/-- The observed pruning discrepancy is an exact signed difference,
including the scaling factor relative to the full residue space. -/
theorem prune_identity (k : ℕ) (x : ℤ) (Z : ℕ → ℝ) :
    hist k x Z - 2/3 * allHist k x Z = observe k x (fun w => Z (ones w)) pruneError := by
  unfold hist pruned allHist observe
  rw [full_paths, ← paths_mul, ← paths_sub]
  apply paths_congr
  intro w _ y
  unfold pruneError
  ring

/-- Cut immediately before the final tick, *before pruning*. Doubling
always works. The odd inverse requires exactly y ≡ −1 modulo three.
Relative to the fresh trial its weight error is (3·indicator − 1)/4. -/
theorem last_tick (k : ℕ) (x : ℤ) (Z : ℕ → ℝ) :
    allHist (k+1) x Z - allHist k x (next Z) =
      1/4 * observe k x (fun w => Z (ones w + 1)) (bias 1) := by
  unfold allHist observe
  rw [full_paths, full_paths, paths_cut, ← paths_sub, ← paths_mul]
  apply paths_congr
  intro w _ y
  simp only [paths, ones_append, ones, add_zero, next, bias, pow_one, q]
  split_ifs <;> first | omega | ring

/-- A uniform norm estimate stated in dual form. For fixed k and x
take Z to be the sign of the discrepancy in each bin to recover the
sum of absolute masses. There is no factor one half in this norm. -/
def OneStep (B c : ℝ) : Prop :=
  ∀ k : ℕ, ∀ x : ℤ, ∀ Z : ℕ → ℝ, Test Z →
    |hist (k+1) x Z - hist k x (next Z)| ≤ B * rate c k

/-- Assemble the three errors. No limit theorem or assumption on the
size of a pruned tree enters the one-step estimate. -/
theorem one_step : ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ OneStep B c := by
  obtain ⟨K,c,hK,hc,hb⟩ := blocks Marked.block_settings
  have hd : 0 < (2:ℕ)^60 := by positivity
  have he : Even ((2:ℕ)^60) := even_iff_two_dvd.mpr (dvd_pow_self _ (by decide))
  -- Apply the two endpoint probes independently. The first removes dead leaves.
  -- The second selects the class where the last odd inverse exists.
  obtain ⟨A,hA,ha⟩ := (prune_small hd he hK hc hb).all_depths hd hc
  obtain ⟨D,hD,ht⟩ := (trit_small hd hK hc hb turns_block).all_depths hd hc
  refine ⟨2*A+D/6, c/2, by positivity, by positivity, ?_⟩
  intro k x Z hz
  -- Two pruning comparisons and a trit cost scaled by (2/3)·(1/4).
  -- Pay the pruning error at both depths, then the residue error at k against
  -- the translated test i ↦ Z(i+1). The latter enters with factor (2/3)/4.
  have h₁ := (ha (k+1) x Z hz).trans (mul_le_mul_of_nonneg_left
    (rate_mono (by positivity) (show k ≤ k+1 by omega)) hA.le)
  have h₂ := ha k x (next Z) hz.next
  have h₃ := ht k x (fun i => Z (i+1)) (fun _ => hz _)
  rw [← prune_identity] at h₁ h₂
  have e := last_tick k x Z
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,e]

end Collatz.Profile
