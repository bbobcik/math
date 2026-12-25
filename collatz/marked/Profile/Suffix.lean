import Profile.Probe

/-!
# Two suffix tests

* Exactly one success in an even block detects a unit. In each successive
  pair of possible positions precisely one works for any unit. There is
  no restriction on the endpoint *after* that success.
* All successes detect a single residue modulo 3^d. A preliminary
  rotation will later supply the other residues we need.

These are identities for the actual integer recursion. The same events
under the independent trials give the normalizing constants. Both events
are very unlikely at the chosen block size, but of positive probability.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open MathFind.Bridge

/-- Indicator of a prescribed number of successes. -/
def exactly (i m : ℕ) : ℝ := if m = i then 1 else 0

/-- The probability of exactly i successes in n independent trials. -/
def chance (n i : ℕ) : ℝ := avg n (fun w => exactly i (ones w))

/-- Entering a success leaves the test for the remaining count. -/
private theorem after_one (m i : ℕ) : exactly (i+1) (m+1) = exactly i m := by
  simp [exactly]

/-- At count zero the inverse tree has only the all-doubling path. -/
private theorem no_success (n : ℕ) (x : ℤ) :
    paths n x (fun w _ => exactly 0 (ones w)) = q^n := by
  simpa [noneHit,exactly] using doublings n x (fun _ => 1)

/-- The same word has probability q^n under the independent law. -/
theorem chance_zero (n : ℕ) : chance n 0 = q^n := by
  induction n with
  | zero => simp [chance,avg,exactly,ones]
  | succ n ih =>
    unfold chance at *
    rw [avg]
    have h (m : ℕ) : exactly 0 (m+1) = 0 := by simp [exactly]
    simp only [ones, h, avg_const]
    rw [ih, pow_succ']
    unfold q
    ring

/-- Separate the first trial. This formula includes counts beyond the
support and will also be used for the all-success event. -/
theorem chance_step (n i : ℕ) :
    chance (n+1) (i+1) = q * chance n (i+1) + 1/4 * chance n i := by
  simp only [chance, avg, ones, after_one, q]

/-- The one-success event always has positive probability once there
is at least one place for that success. -/
theorem chance_one_pos {n : ℕ} (hn : 0 < n) : 0 < chance n 1 := by
  have hq : 0 < q := by norm_num [q]
  induction n with
  | zero => omega
  | succ n ih =>
    rw [chance_step, chance_zero]
    have h : 0 ≤ chance n 1 := by
      by_cases he : n = 0
      · simp [he,chance,avg,ones,exactly]
      exact (ih (by omega)).le
    positivity

/-- For inverse paths one success in the first position is possible only
on one of the two unit classes. Afterwards every bit must be zero. -/
private theorem single_step (n : ℕ) (x : ℤ) :
    paths (n+1) x (fun w _ => exactly 1 (ones w)) =
      q * paths n (2*x) (fun w _ => exactly 1 (ones w)) +
      if 3 ∣ 2*x-1 then q * q^n else 0 := by
  simp only [paths, ones, after_one _ 0, no_success]

/-- Pair the first two positions. If neither succeeds we start again at
4x, whose unit test equals that of x. Otherwise there is precisely one
available position for a unit and none for a nonunit. The factor 3/2 is
the ratio of the two payments for each such pair. -/
theorem single_even (n : ℕ) (x : ℤ) :
    paths (n+n) x (fun w _ => exactly 1 (ones w)) =
      chance (n+n) 1 * (3/2 * live x) := by
  -- For a pair of possible positions the two tests are at x and 2*x. Precisely
  -- one is 2 modulo 3 for a unit. Both tests fail for a nonunit.
  induction n generalizing x with
  | zero => simp [paths, chance, avg, exactly, ones]
  | succ n ih =>
    rw [show n.succ+n.succ = n+n+1+1 by omega, single_step, single_step, ih,
      chance_step, chance_step, chance_zero, chance_zero, pow_succ]
    unfold live q
    rcases (show x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 by omega) with hx|hx|hx <;>
      split_ifs <;> first | omega | ring

/-- Error made by using the factor 2/3 on the full tree. It is measured
against every bounded test on histories, including a different sign at
each history. -/
def pruneError (y : ℤ) : ℝ := live y - 2/3

/-- The exact even-block count turns the signed block estimate into a
comparison between the pruned and unpruned measures. -/
theorem prune_small {d : ℕ} {B c : ℝ} (hd : 0 < d) (he : Even d)
    (hB : 0 < B) (hc : 0 < c) (hb : BlockBound d B c) :
    Small d c pruneError := by
  have hp := chance_one_pos hd
  have h := rotated_excess hB hc hb (g:=exactly 1)
    (by intro i; unfold exactly; split <;> norm_num) 0
  -- The factor 2/(3α), where α is the positive one-success probability, converts
  -- the exact excess (3α/2)·live − α to live − 2/3.
  have hs := h.scale (2/(3*chance d 1)) (by positivity)
  have heq : (fun y : ℤ => 2/(3*chance d 1) * excess d (exactly 1) (2^(0*d)*y)) =
      pruneError := by
    funext y
    simp only [zero_mul, pow_zero, one_mul, excess, pruneError]
    obtain ⟨n,rfl⟩ := he
    rw [single_even]
    change 2/(3*chance (n+n) 1) * (_ - chance (n+n) 1) = _
    field_simp
  exact heq ▸ hs

/-- All n bits cannot be one if the first is zero. This single support
observation applies before either the arithmetic or probabilistic sum. -/
private theorem overfull (n : ℕ) (w : Word) (hw : w.length = n) :
    exactly (n+1) (ones w) = 0 := by
  have h := High.ones_le_length w
  exact ite_eq_right (by omega : ones w ≠ n+1)

/-- Probability of the all-success block. -/
theorem chance_all (n : ℕ) : chance n n = (1/4:ℝ)^n := by
  induction n with
  | zero => simp [chance,avg,exactly,ones]
  | succ n ih =>
    have h : chance n (n+1) = 0 :=
      (avg_eqOn n (g:=fun _ => 0) (overfull n)).trans (avg_const _ _)
    rw [chance_step, h, ih, pow_succ']
    ring

/-- Adding one to the current label turns a run of odd inverse steps
into multiplication by 2/3. Cancel the factor of two at every precision. -/
private theorem lift_hit (x : ℤ) (n : ℕ) :
    (3:ℤ)^(n+1) ∣ x+1 ↔ 3 ∣ 2*x-1 ∧ (3:ℤ)^n ∣ (2*x-1)/3+1 := by
  rw [pow_succ']
  constructor
  · intro h
    have hu : 3 ∣ x+1 := dvd_trans (dvd_mul_right _ _) h
    refine ⟨by omega, Int.dvd_of_mul_dvd_mul_left (by decide : (3:ℤ) ≠ 0) ?_⟩
    rw [show 3*((2*x-1)/3+1) = 2*(x+1) by omega]
    exact dvd_mul_of_dvd_right h _
  · rintro ⟨hu,hh⟩
    have hh' := mul_dvd_mul_left (3:ℤ) hh
    rw [show 3*((2*x-1)/3+1) = 2*(x+1) by omega] at hh'
    rw [← pow_succ'] at hh' ⊢
    exact (IsCoprime.pow_left (show IsCoprime (3:ℤ) 2 from ⟨1,-1,by norm_num⟩)
      (m:=n+1)).dvd_of_dvd_mul_left hh'

/-- The all-ones word selects exactly the class −1 modulo 3^n.
No condition is imposed on the unit status of the new endpoint. -/
theorem run_ones (n : ℕ) (x : ℤ) :
    paths n x (fun w _ => exactly n (ones w)) =
      if (3:ℤ)^n ∣ x+1 then q^n else 0 := by
  induction n generalizing x with
  | zero => simp [paths, exactly, ones]
  | succ n ih =>
    have h : paths n (2*x) (fun w _ => exactly (n+1) (ones w)) = 0 :=
      (paths_congr n _ (G:=fun _ _ => 0) (fun w hw _ => overfull n w hw)).trans
        (paths_zero _ _)
    simp only [paths, ones, after_one, h, ih, lift_hit, pow_succ' q]
    split_ifs <;> first | tauto | simp_all

/-- Residue density less one, relative to uniform mass on *all* residues.
The two inputs n and z will be the precision and a rotated label. -/
def bias (n : ℕ) (z : ℤ) : ℝ := (if (3:ℤ)^n ∣ z+1 then (3:ℝ)^n else 0) - 1

/-- Translate the all-ones event to a discrepancy for one residue class. -/
theorem run_small {d : ℕ} {B c : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hb : BlockBound d B c) (r : ℕ) :
    Small d c (fun y => bias d ((2^d)^r*y)) := by
  have h := rotated_excess hB hc hb (g:=exactly d)
    (by intro i; unfold exactly; split <;> norm_num) r
  -- Divide by the trial probability 4^(−d). The single legal word pays q^d,
  -- so its relative weight is exactly 3^d.
  have hs := h.scale (4^d) (by positivity)
  have heq (y : ℤ) : (4:ℝ)^d * excess d (exactly d) (2^(r*d)*y) =
      bias d ((2^d)^r*y) := by
    unfold excess bias
    rw [run_ones, show avg d (fun w => exactly d (ones w)) = _ from chance_all d,
      Nat.mul_comm r d, pow_mul, mul_sub, ← mul_pow]
    unfold q
    split
    · rw [← mul_pow]
      norm_num
    · norm_num
  simp_rw [heq] at hs
  exact hs

end Collatz.Profile
