module

public import Triples.Mix
import Mathlib.Tactic.Linarith

/-!
# The cost of the switch (Section 3)

The last K inputs of the negative stretch may have fewer than K
prescribed low bits left. We bound each by K. The positive stretch
is prescribed through its endpoint, so it incurs no corresponding
boundary loss. The resulting error K² suffices below the square root.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples

theorem copies_le (z K : ℕ) : copies z K ≤ K := by
  induction K with
  | zero => rfl
  | succ k ih => rw [copies]; split <;> omega

theorem cost_le (x : ℕ → ℕ) (K n : ℕ) : cost x K n ≤ n*K := by
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    rw [cost,Nat.succ_mul]
    exact Nat.add_le_add ih (copies_le _ _)

/-- The first template is fixed by the gaps alone as long as K
further steps remain before the switch. -/
theorem first_cost {x : ℕ → ℕ} {n b K : ℕ}
    (p : Diagram x (schedule n) (n+b)) (wide : 24 ≤ K) :
    cost x K n ≤ charges negRow n + K^2 := by
  have slice : Diagram x (schedule n) n :=
    ⟨fun i h => p.odd i (by omega),fun i j h l => p.mono i j h (by omega),
      fun i h => p.rise i (by omega),fun i h => p.step i (by omega)⟩
  have same : ∀ i < n, schedule n (i+1)-schedule n i = (negRow i).gap := by
    intro i hi
    rw [schedule_left hi,schedule_left hi.le]
    exact Nat.add_sub_cancel_left _ _
  have last : Matches (x n) (negRow n).z 0 := by simp [Matches,Int.ModEq]
  have front : ∀ t ≤ n-K, cost x K t = charges negRow t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ i ih =>
      have m := imitate slice negRow neg_checked same last i (by omega)
      rw [cost,ih (by omega),(neg_checked i).copies_eq wide (m.lower (by omega))]
      rfl
  have mono : ∀ t ≤ n, charges negRow t ≤ charges negRow n := by
    intro t ht
    unfold charges
    conv => rhs; rw [← Nat.add_sub_of_le ht,prefix_split]
    omega
  have eq := cost_split x K (n-K) (n-(n-K))
  rw [Nat.add_sub_of_le (Nat.sub_le n K),front _ le_rfl] at eq
  rw [eq,pow_two]
  exact Nat.add_le_add (mono _ (by omega))
    ((cost_le _ _ _).trans (Nat.mul_le_mul_right K (by omega)))

/-- The suffix agrees at all K positions because the terminal
residue itself was prescribed. -/
theorem last_cost {x : ℕ → ℕ} {n b K : ℕ}
    (p : Diagram x (schedule n) (n+b)) (wide : 24 ≤ K)
    (last : Matches (x (n+b)) (posRow b).z K) :
    cost (fromTime x n) K b = charges posRow b := by
  have slice := p.slice n b le_rfl
  refine imitation_cost slice posRow pos_checked ?_ wide last
  intro i _
  unfold offsets
  rw [schedule_right,schedule_right,schedule_left le_rfl]
  simp only [Nat.add_sub_cancel_left,gaps,prefixSum]

/-- A concrete positive witness for the narrow-window upper bound.
Both n and b depend on N, and the lift can also depend on K. -/
theorem switch_lift (N K : ℕ) (pos : 0 < N) (wide : 24 ≤ K) :
    ∃ x, Excursion x N ∧ x 0%12 = 3 ∧
      (cost x K N : ℝ) ≤ lowerMean*N + (K : ℝ)^2 + 9 := by
  let b := ⌊share*N⌋₊
  let n := N-b
  have low : (b : ℝ) ≤ share*N := Nat.floor_le (mul_nonneg share_range.1.le (Nat.cast_nonneg _))
  have high : share*N < (b : ℝ)+1 := Nat.lt_floor_add_one _
  have lt : b < N := by
    have := mul_lt_mul_of_pos_right share_range.2 (by positivity : 0 < (N : ℝ))
    rw [one_mul] at this
    exact Nat.cast_lt.mp (low.trans_lt this)
  have size : n+b = N := Nat.sub_add_cancel lt.le
  have budget : (b : ℝ) ≤ share*(n+b : ℕ) := by rwa [size]
  obtain ⟨x,exc,p,mult,last⟩ := lift_excursion (schedule n) N K (by rw [schedule_left (Nat.zero_le n)]; rfl)
    (fun i _ => schedule_inc n i) (fun i _ hi => schedule_slope budget i (by omega))
    (by omega) _ (pos_checked b).1
  have first : schedule n 1 = 1 := by rw [schedule_left (by unfold n; omega)]; rfl
  refine ⟨x,exc,p.start_class (by rw [schedule_left (Nat.zero_le n)]; rfl) first pos mult,?_⟩
  rw [← size] at p last
  have bound : cost x K N ≤ charges negRow n + K^2 + charges posRow b := by
    rw [← size,cost_split,last_cost p wide last]
    exact Nat.add_le_add_right (first_cost p wide) _
  have a : 3*(charges negRow n : ℝ) ≤ 4*n+24 := by exact_mod_cast (negative_prefix n).2
  have d : 3*(charges posRow b : ℝ) ≤ b := by exact_mod_cast (positive_prefix b).2
  have c : (cost x K N : ℝ) ≤ charges negRow n+(K : ℝ)^2+charges posRow b := by
    exact_mod_cast bound
  have eq : (n : ℝ)+b = N := by exact_mod_cast size
  unfold lowerMean
  unfold share at high
  linarith only [a,d,c,eq,high]

end Collatz.Triples
