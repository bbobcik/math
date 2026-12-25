import Profile.Limit

/-!
# First visits to 1 in the shortcut clock

Every earlier visit to 1 forces the orbit to stay on the cycle
1 → 2 → 1. Among starts at 1 after k+2 steps, exactly the starts
already at 1 after k steps must therefore be removed. This calculation
is special to the target and to the one-halving clock.

The first visit at time zero includes the starting integer 1 itself.
No bound on the size of the starting integer is imposed.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open ApplegateLagarias Filter Function
open scoped Topology

/-- Pruned starts with their *first* forward visit to 1 at tick k. -/
def visits (k : ℕ) : Set ℤ :=
  {z | T^[k] z = 1 ∧ ¬3 ∣ z ∧ ∀ j < k, T^[j] z ≠ 1}

/-- Unnormalized first-visit count, distinct from countStar k 1. -/
def hits (k : ℕ) : ℕ := (visits k).ncard

/-- The all-doubling inverse word produces a first visitor at *every*
depth. Forward from 2^k, each of the k steps removes a factor of two.
The base case is the visit by 1 itself at time zero. -/
theorem power_visit (k : ℕ) : (2:ℤ)^k ∈ visits k := by
  induction k with
  | zero => norm_num [visits]
  | succ k ih =>
    obtain ⟨hEnd,hUnit,hFirst⟩ := ih
    rw [pow_succ']
    have step : T (2 * (2:ℤ)^k) = 2^k := by
      rw [T,ite_eq_left (even_two_mul _)]
      omega
    -- Doubling preserves the unit condition. A visit earlier than
    -- k+1 would either be at the even starting integer or give an
    -- earlier visit on the remaining path from 2^k.
    refine ⟨by rw [iterate_succ_apply,step,hEnd], by omega, ?_⟩
    rintro (_ | j) hj
    · change 2 * (2:ℤ)^k ≠ 1
      omega
    · rw [iterate_succ_apply,step]
      exact hFirst j (Nat.lt_of_succ_lt_succ hj)

/-- In particular the first-visit histogram can always be normalized.
Finiteness matters because the natural cardinality of an infinite set
in Lean is zero, even when it contains a specified witness. -/
theorem hits_pos (k : ℕ) : 0 < hits k := by
  have hf : (visits k).Finite := (finite k 1).2.subset fun _ hz => ⟨hz.1,hz.2.1⟩
  exact (Set.ncard_pos hf).mpr ⟨_,power_visit k⟩

/-- The two-step return is measured in shortcut ticks. -/
private theorem cycle_one : T^[2] 1 = 1 := by
  norm_num [Function.iterate_succ_apply, T, Int.even_iff]

/-- Every point on the forward orbit of 1 has period dividing two.
Commuting two iterates avoids any parity case split in the visit proof. -/
private theorem on_cycle (n : ℕ) : T^[2] (T^[n] 1) = T^[n] 1 := by
  rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, cycle_one]

/-- Difference of two forward fibers. The one intervening time k+1
is exceptional in the proof because it is later than the cut k. -/
theorem first_fiber (k : ℕ) :
    visits (k+2) =
      {z : ℤ | T^[k+2] z = 1 ∧ ¬3 ∣ z} \ {z : ℤ | T^[k] z = 1 ∧ ¬3 ∣ z} := by
  ext z
  constructor
  · rintro ⟨h,hz,hf⟩
    exact ⟨⟨h,hz⟩,fun ht => hf k (by omega) ht.1⟩
  · rintro ⟨⟨h,hz⟩,hn⟩
    refine ⟨h,hz,?_⟩
    intro j hj he
    by_cases hj' : j ≤ k
    · have h₀ : T^[k] z = T^[k-j] 1 := by
        rw [← he, ← iterate_add_apply, Nat.sub_add_cancel hj']
      rw [show k+2=2+k by omega, iterate_add_apply,h₀,on_cycle] at h
      exact hn ⟨h₀.trans h,hz⟩
    · have hj'' : j = k+1 := by omega
      rw [hj''] at he
      rw [iterate_succ_apply',he] at h
      norm_num [T,Int.even_iff] at h

/-- Earlier visitors form a subset, not merely a set of the same size
as the earlier level. Addition of natural counts avoids subtraction
at zero and verifies the required inclusion. -/
theorem visits_add (k : ℕ) : hits (k+2) + countStar k 1 = countStar (k+2) 1 := by
  unfold hits countStar
  rw [first_fiber]
  -- The inclusion follows from one full turn around the cycle. Finiteness lets
  -- us count the disjoint pieces by natural addition.
  apply Set.ncard_sdiff_add_ncard_of_subset _ (finite (k+2) 1).2
  rintro z ⟨hz,hu⟩
  exact ⟨by rw [Nat.add_comm k 2,iterate_add_apply,hz,cycle_one],hu⟩

/-- First visits inherit the same profile at 1 with the two-step cycle
weight 9/16 removed. -/
theorem first_limit :
    Tendsto (fun k : ℕ => q^(k+2) * (hits (k+2):ℝ)) atTop (𝓝 (7/16 * profile 1)) := by
  have ht := total_limit 1
  have hs := (ht.comp (tendsto_add_atTop_nat 2)).sub (ht.const_mul (q^2))
  rw [show profile 1 - q^2 * profile 1 = 7/16 * profile 1 by unfold q; ring] at hs
  apply hs.congr'
  filter_upwards with k
  simp only [Function.comp_def,total_eq _ 1 (by decide),← visits_add,Nat.cast_add,q,pow_add]
  ring

/-- Among all visitors at a given depth, first visitors have a positive
limiting share. The witness in `power_visit` alone gives no such share. -/
theorem first_fraction :
    Tendsto (fun k : ℕ => (hits (k+2):ℝ) / countStar (k+2) 1)
      atTop (𝓝 (7/16:ℝ)) := by
  have hp := root_one.1
  have ht := first_limit.div (root_one.2.comp (tendsto_add_atTop_nat 2)) hp.ne'
  rw [mul_div_cancel_right₀ _ hp.ne'] at ht
  apply ht.congr'
  filter_upwards with k
  exact mul_div_mul_left _ _ (by unfold q; positivity : q^(k+2) ≠ 0)

/-- The ratio of consecutive first-visit counts tends to 4/3 in this
clock. Positivity of the scaled limit justifies the division eventually. -/
theorem first_ratio :
    Tendsto (fun k : ℕ => (hits (k+3):ℝ) / hits (k+2)) atTop (𝓝 (4/3:ℝ)) := by
  have hp := root_one.1
  have hu : 7/16 * profile 1 ≠ 0 := by positivity
  -- Divide two consecutive normalized first-visit counts. The nonzero limit
  -- permits division and cancels, leaving one power of 4/3.
  have ht := ((first_limit.comp (tendsto_add_atTop_nat 1)).div first_limit hu).const_mul (4/3)
  rw [div_self hu,mul_one] at ht
  apply ht.congr'
  filter_upwards with k
  change 4/3 * (q^(k+3) * (hits (k+3):ℝ) / (q^(k+2) * (hits (k+2):ℝ))) = _
  rw [pow_succ q (k+2),mul_assoc, mul_div_mul_left _ _ (by unfold q; positivity : q^(k+2) ≠ 0)]
  unfold q
  ring

end Collatz.Profile
