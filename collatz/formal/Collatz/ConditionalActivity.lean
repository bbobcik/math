module

public import Collatz.Histories
public import Collatz.WindowActivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropy gain averaged over histories

Average the addition bound over countably many histories.
The output may be translated by a carry known from the history.
A separate comparison bounds the excess after revealing more history.
-/

@[expose] public section
noncomputable section
namespace Information.Sample
open Real Finset FiniteEntropy
variable {X I G : Type*} [DecidableEq I] (s : Information.Sample X) (e : X → I)

/-- At fixed history the carry just permutes the output alphabet. -/
theorem sum_entropy [Fintype G] [DecidableEq G] [AddCommGroup G]
    (a b z : X → G) (carry : I → G) (plus : ∀ x, z x = a x + b x + carry (e x)) (i : I) :
    FiniteEntropy.H (row (shear (s.table e a b i))) = FiniteEntropy.H (s.cond e z i) := by
  have eq (v : G) : s.cond e z i (v + carry i) = row (shear (s.table e a b i)) v := by
    rw [s.recode e (fun x => (a x, b x)) z i (fun u => u.1 + u.2 + carry i)
      (fun x h => by rw [plus, h]), Fintype.sum_prod_type, sum_comm]
    simp [row, shear, table, ← eq_sub_iff_add_eq]
  unfold FiniteEntropy.H
  rw [← Equiv.sum_comp (Equiv.addRight (carry i)) (fun j => negMulLog (s.cond e z i j))]
  simp only [Equiv.coe_addRight, eq]

/-- Every positive conditional atom also has positive marginal mass. -/
theorem support {A : Type*} [DecidableEq A] (z : X → A) {i : I}
    (live : 0 < s.weight e i) (y : A) (h : 0 < s.cond e z i y) :
    0 < ObservedEntropy.dist z s.p y := by
  apply (mul_pos live h).trans_le
  rw [s.factor]
  apply hasSum_le _ (ObservedEntropy.fiber _ s.total.summable _)
    (ObservedEntropy.fiber _ s.total.summable _)
  intro x
  by_cases b : z x = y
  · simp [b]; split <;> simp [s.pos]
  simp [b]

variable {K : ℕ} {p : StationaryWords.Law}
open StationaryWords

/-- Predicting from the unconditional output distribution bounds
conditional entropy by the rate plus conditional excess surprise. -/
theorem output_cost (z : X → ZMod (3 ^ K)) (marg : ObservedEntropy.dist z s.p = digitLaw p K)
    {i : I} (live : 0 < s.weight e i) :
    FiniteEntropy.H (s.cond e z i) ≤ K * tritRate p +
      ∑ y, s.cond e z i y * excess p K y := by
  have mass := s.cond_sum e z live
  have total : ∑ y, ObservedEntropy.dist z s.p y = 1 := by
    simpa only [tsum_fintype] using (ObservedEntropy.total_dist z s.total).tsum_eq
  have bound := reference_entropy (s.cond_pos e z i) mass
    (fun y => (ObservedEntropy.probability z s.total s.pos y).1) total (s.support e z live)
  rw [marg] at bound
  apply bound.trans
  calc
    _ ≤ ∑ y, s.cond e z i y * (K * tritRate p + excess p K y) := by
      apply sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (s.cond_pos e z i y)
      have := le_max_right (0 : ℝ) (-log (digitLaw p K y) - K * tritRate p)
      unfold excess
      linarith
    _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, mass, one_mul]

/-- Sum of the two conditional mutual informations, expressed using
only entropy differences so that adjacent windows can telescope. -/
def payment [DecidableEq G] (a b z : X → G) :=
  s.after e z - s.after e a +
    2 * (s.after e a + s.after e b - s.after e (fun x => (a x, b x)))

/-- Sum the entropy charges over histories where the carry is fixed. -/
theorem payment_sum [Fintype G] [DecidableEq G] [AddCommGroup G]
    (a b z : X → G) (carry : I → G) (plus : ∀ x, z x = a x + b x + carry (e x)) :
    HasSum (fun i => s.weight e i * FiniteEntropy.charge (s.table e a b i))
      (s.payment e a b z) := by
  apply (((s.chain e z).sub (s.chain e a)).add ((s.mutual_sum e a b).mul_left 2)).congr_fun
  intro i
  rw [FiniteEntropy.charge, s.sum_entropy e a b z carry plus, s.rows]
  ring

/-- For fixed width, the same coefficient works for every position,
sample space, choice of histories and known carry. -/
theorem conditional_activity [NeZero K] (tag : ZMod (3 ^ K) →+* ZMod 3)
    {δ B : ℝ} (gap : tritRate p + δ < log 3) (hd : 0 < δ) (hb : 0 < B) :
    ∃ M : ℝ, 0 < M ∧ ∀ {U J : Type} [DecidableEq J] (t : Information.Sample U)
      (hist : U → J) (a b z : U → ZMod (3 ^ K)) (carry : J → ZMod (3 ^ K)),
      (∀ x, z x = a x + b x + carry (hist x)) →
      ∀ E : ℝ, HasSum (fun i => t.weight hist i *
        max 0 (FiniteEntropy.H (t.cond hist z i) - K * tritRate p)) E →
      t.after hist (fun x => tag (b x)) ≤ B + (3 / (K * δ)) * E +
        M * t.payment hist a b z := by
  obtain ⟨M, hm, bound⟩ := activity tag gap hd hb
  refine ⟨M, hm, ?_⟩
  intro U J _ t hist a b z carry plus E ex
  -- Keep the coefficient independent of the history before averaging.
  let L : ℝ := 3 / (K * δ)
  have base := (t.weights hist).mul_right B
  rw [one_mul] at base
  apply hasSum_le _ (t.chain hist (fun x => tag (b x)))
    ((base.add (ex.mul_left L)).add ((t.payment_sum hist a b z carry plus).mul_left M))
  intro i
  rcases (t.weight_pos hist i).eq_or_lt with zero | live
  · simp [← zero]
  have low : t.cond hist (fun x => tag (b x)) i = observe tag (col (t.table hist a b i)) := by
    rw [t.cols]
    funext y
    exact t.recode hist b _ i tag (fun _ _ => rfl) y
  have le := bound _ (t.table_law hist a b live)
    (max 0 (FiniteEntropy.H (t.cond hist z i) - K * tritRate p)) (le_max_left _ _)
    (by rw [t.sum_entropy hist a b z carry plus]
        linarith [le_max_right (0 : ℝ) (FiniteEntropy.H (t.cond hist z i) - K * tritRate p)])
  rw [low]
  apply (mul_le_mul_of_nonneg_left le live.le).trans
  unfold L
  exact le_of_eq (by ring)

end Information.Sample
