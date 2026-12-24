module

public import Collatz.MenuTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transporting a test across a block boundary

Pull a fair test of the next boundary back to the current
ternary digits. Giving the pending list and the terminal digits
determines the current digits. The finite cost of describing the
pending list is independent of the test horizon.
-/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open StationaryWords GapBias Finset Real

/-- Finite list of possible pending words, allowing every length up to the block size. -/
def pending (m K : ℕ) := (range (m + 1)).biUnion (alphabet K)

/-- The plan invariants place its unread suffix inside the finite test alphabet. -/
theorem Plan.mem_pending {m K : ℕ} (s : Plan m K) : s.todo ∈ pending m K := by
  refine mem_biUnion.mpr ⟨s.todo.length, mem_range.mpr (Nat.lt_succ_of_le s.length),
    (mem_alphabet ..).mpr ⟨rfl, ?_⟩⟩
  intro i hi
  have aux (u : List ℕ) (h : i ∈ u) : i < cost u := by
    induction u with
    | nil => simp at h
    | cons j u ih =>
      rw [cost]
      rcases List.mem_cons.mp h with rfl | a
      · omega
      have := ih a
      omega
  exact (aux _ (List.mem_reverse.mpr hi)).trans_le s.budget

/-- Two possible first trits. -/
def base (b : Bool) : Root := if b then ⟨1, by decide⟩ else ⟨2, by decide⟩

/-- Separate the nonzero bottom trit from the remaining n freely chosen trits. -/
theorem represent (n : ℕ) (x : Root) : ∃ b, ∃ y : ZMod (3 ^ n),
    x.val ≡ (raiseUnit (base b) y.val).val [MOD 3 ^ (n + 1)] := by
  have h := x.property
  obtain ⟨b, hb⟩ : ∃ b, (base b).val = x.val % 3 := by
    by_cases e : x.val % 3 = 1
    · exact ⟨true, e.symm⟩
    exact ⟨false, by change 2 = x.val % 3; omega⟩
  refine ⟨b, ↑(x.val / 3), ?_⟩
  have a : x.val / 3 ≡ (↑(x.val / 3) : ZMod (3 ^ n)).val [MOD 3 ^ n] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (ZMod.natCast_zmod_val _).symm
  have d := (a.mul_left' 3).add_left (x.val % 3)
  rw [Nat.mod_add_div] at d
  rw [pow_succ']
  simpa only [raiseUnit, hb] using d

/-- Recover the starting residue by running the pending gaps back from their endpoint. -/
def initial (n : ℕ) (u : List ℕ) (y : Root) : ZMod (3 ^ n) :=
  ↑(bias u.reverse + 3 ^ u.length * y.val) * (2 ^ cost u.reverse : ZMod (3 ^ n))⁻¹

/-- Knowing the endpoint to the stated precision suffices for exact start recovery. -/
theorem Plan.initial_eq {m K n : ℕ} (s : Plan m K) {y : Root}
    (eq : s.stop.val ≡ y.val [MOD 3 ^ (n + 1)]) :
    initial n s.todo y = (s.start.val : ZMod (3 ^ n)) := by
  have e := (eq.of_dvd (pow_dvd_pow _ (Nat.le_succ n))).mul_left (3 ^ s.todo.length)
  have t := (ZMod.natCast_eq_natCast_iff ..).mpr (e.add_left (bias s.todo.reverse))
  rw [← s.path.affine] at t
  unfold initial
  rw [← t, Nat.cast_mul, mul_comm]
  have unit := (ZMod.isUnit_iff_coprime _ _).mpr
    (((by decide : Nat.Coprime 2 3).pow_left (cost s.todo.reverse)).pow_right n)
  rw [Nat.cast_pow, Nat.cast_ofNat] at unit ⊢
  rw [← mul_assoc, ZMod.inv_mul_of_unit _ unit, one_mul]

/-- Aggregate by the current label. An extra unit of weight at each
label keeps the logarithm defined even outside the realized support. -/
theorem endpoint_test {n : ℕ} (m K : ℕ) {f : Root → ℝ} (hf : Local n f)
    (pos : ∀ x, 0 < f x) (cap : ∀ x, lifts n x f ≤ (3 : ℝ) ^ n) :
    ∃ w : ZMod (3 ^ n) → ℝ, (∀ y, 0 < w y) ∧
      (∑ y, w y ≤ (3 : ℝ) ^ n * (1 + 2 * (pending m K).card)) ∧
      ∀ s : Plan m K, f s.stop ≤ w s.start.val := by
  -- The two values of the first unit digit share the same space of higher digits.
  let I := Bool × ZMod (3 ^ n)
  let root (i : I) := raiseUnit (base i.1) i.2.val
  let give (u : List ℕ) (i : I) (y : ZMod (3 ^ n)) :=
    if initial n u (root i) = y then f (root i) else 0
  have nn (u i y) : 0 ≤ give u i y := by unfold give; split <;> simp [(pos _).le]
  have sum (u : List ℕ) : ∑ i : I, ∑ y, give u i y ≤ 2 * (3 : ℝ) ^ n := by
    simp only [give, sum_ite_eq, mem_univ, ↓reduceIte]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, two_mul]
    exact add_le_add (cap _) (cap _)
  let w (y : ZMod (3 ^ n)) := 1 + ∑ u ∈ pending m K, ∑ i : I, give u i y
  refine ⟨w, fun y => add_pos_of_pos_of_nonneg one_pos
    (sum_nonneg fun u _ => sum_nonneg fun i _ => nn u i y), ?_, ?_⟩
  · unfold w
    rw [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, mul_one, sum_comm]
    have a := sum_le_sum (s := pending m K) (fun u _ => sum u)
    rw [sum_const, nsmul_eq_mul] at a
    refine le_trans (add_le_add_right (le_trans ?_ a) _) (by ring_nf; exact le_rfl)
    exact sum_le_sum fun u _ => (sum_comm ..).le
  intro s
  obtain ⟨b, y, e⟩ := represent n s.stop
  let i : I := (b, y)
  have eq : give s.todo i s.start.val = f s.stop := by
    unfold give
    rw [ite_eq_left (s.initial_eq e), hf _ _ e]
  rw [← eq]
  apply le_add_of_nonneg_of_le zero_le_one
  refine le_trans (single_le_sum (f := fun j => give s.todo j s.start.val)
    (fun j _ => nn _ j _) (mem_univ i)) ?_
  exact single_le_sum (f := fun u => ∑ j : I, give u j s.start.val)
    (fun u _ => sum_nonneg fun j _ => nn u j _) s.mem_pending

end Collatz.InverseTree
