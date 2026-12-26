module

public import Triples.Absorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing area with the lifetime moment (Section 5)

The sum of run widths counts occupied digit positions over all rows.
A chain with n occurrences and final width g uses at most n(g+2n)
positions. If a single lifetime already lasts for a fixed fraction
of the observation length, it gives the required moment by itself.
Otherwise disjointness at the last row limits the contribution of
the remaining widths. This avoids any estimate on fractional powers
of an unknown moment.
-/

@[expose] public section
noncomputable section
namespace Collatz.Triples

/-- Number of occupied cells of a chain. -/
theorem Lifetime.area (a : Lifetime) (live : 0 < a.n) :
    width a.runs ≤ 4 * a.n * a.n + residual a * a.n := by
  have cmp : width a.runs ≤ (a.runs.map (fun _ => a.g + 2*a.n)).sum := by
    refine List.sum_le_sum fun r hr => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact a.sizes i i.isLt
  have len : a.runs.length = a.n := List.length_ofFn
  rw [List.map_const', len, List.sum_replicate, smul_eq_mul] at cmp
  have endBound : a.g ≤ residual a + 2*a.n := by unfold residual; split <;> omega
  nlinarith [Nat.mul_le_mul_left a.n endBound]

/-- Every single chain contributes to the total, also in the presence
of repeated equal occurrences. -/
theorem mass_le_total {β : ℝ} {a : Lifetime} {as : List Lifetime} (mem : a ∈ as) :
    mass β a.n ≤ totalMass β Lifetime.n as := by
  induction as with
  | nil => simp at mem
  | cons b rest ih =>
    rw [show totalMass β Lifetime.n (b :: rest) =
      mass β b.n + totalMass β Lifetime.n rest by rfl]
    rcases List.mem_cons.mp mem with rfl | h
    · exact le_add_of_nonneg_right (totalMass_nonneg _ _ _)
    · exact (ih h).trans (le_add_of_nonneg_left (mass_nonneg _ _))

/-- The factor m^(1−β) converts each lifetime power to an upper
bound for its square, since the lifetime is at most m. -/
private theorem square_bound {β : ℝ} (hb1 : β ≤ 1) {n m : ℕ} (le : n ≤ m) :
    (n : ℝ) * n ≤ (m : ℝ)^(1-β) * mass β n := by
  unfold mass
  by_cases z : n = 0
  · simp [z]
  have pos : 0 < (n : ℝ) := by positivity
  have cmp := Real.rpow_le_rpow pos.le (by exact_mod_cast le : (n : ℝ) ≤ m)
    (sub_nonneg.mpr hb1)
  apply le_trans _ (mul_le_mul_of_nonneg_right cmp (by positivity : 0 ≤ (n : ℝ)^β * n))
  rw [← mul_assoc, ← Real.rpow_add pos, sub_add_cancel, Real.rpow_one]

/-- Area estimate when all lifetimes are short relative to m. -/
private theorem area_short {β q : ℝ} (hb1 : β ≤ 1) (m : ℕ) (as : List Lifetime)
    (live : ∀ a ∈ as, 0 < a.n) (duration : ∀ a ∈ as, a.n ≤ m)
    (small : ∀ a ∈ as, (a.n : ℝ) ≤ q * m) :
    (width (as.map Lifetime.runs).flatten : ℝ) ≤
      4 * (m : ℝ)^(1-β) * totalMass β Lifetime.n as +
      ((as.map residual).sum : ℝ) * (q*m) := by
  induction as with
  | nil => simp [width, totalMass]
  | cons a rest ih =>
    have tail := ih (fun s hs => live s (by simp [hs])) (fun s hs => duration s (by simp [hs]))
      (fun s hs => small s (by simp [hs]))
    have now : (width a.runs : ℝ) ≤ 4 * (a.n : ℝ) * a.n + residual a * (a.n : ℝ) := by
      exact_mod_cast a.area (live a (by simp))
    have sq := square_bound hb1 (duration a (by simp))
    have ends := mul_le_mul_of_nonneg_left (small a (by simp)) (Nat.cast_nonneg (residual a) (α := ℝ))
    have add : width (a.runs ++ (rest.map Lifetime.runs).flatten) =
        width a.runs + width (rest.map Lifetime.runs).flatten := by simp [width]
    simp only [totalMass, List.map_cons, List.flatten_cons, add, Nat.cast_add, List.sum_cons]
      at tail ⊢
    linarith only [tail, now, sq, ends]

/-- An area of at least 2qm² forces a positive multiple of m^(1+β)
in the lifetime moment. The strip has width at most m. -/
theorem area_lower {β q : ℝ} (hb : 0 < β) (hb1 : β < 1) (hq : 0 < q)
    {m : ℕ} (mp : 0 < m) (as : List Lifetime)
    (live : ∀ a ∈ as, 0 < a.n) (duration : ∀ a ∈ as, a.n ≤ m)
    (fit : (as.map residual).sum ≤ m)
    (area : 2*q*m*m ≤ (width (as.map Lifetime.runs).flatten : ℝ)) :
    min (q/4) (q^β*q) * mass β m ≤ totalMass β Lifetime.n as := by
  have pos : (0 : ℝ) < m := by positivity
  by_cases small : ∀ a ∈ as, (a.n : ℝ) ≤ q*m
  · have cmp := area_short hb1.le m as live duration small
    have cap := mul_le_mul_of_nonneg_right
      (by exact_mod_cast fit : ((as.map residual).sum : ℝ) ≤ m)
      (by positivity : 0 ≤ q * (m : ℝ))
    apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (mass_nonneg β m)).trans
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos pos (1-β))
    unfold mass
    rw [mul_left_comm, ← mul_assoc ((m : ℝ)^(1-β)), ← Real.rpow_add pos,
      sub_add_cancel, Real.rpow_one]
    linarith only [area, cmp, cap]
  · push Not at small
    obtain ⟨a, ha, big⟩ := small
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (mass_nonneg β m)).trans
    apply le_trans _ (mass_le_total ha)
    have cmp := mul_le_mul (Real.rpow_le_rpow (by positivity) big.le hb.le) big.le
      (by positivity) (by positivity)
    rw [Real.mul_rpow hq.le pos.le] at cmp
    unfold mass
    linarith only [cmp]

end Collatz.Triples
