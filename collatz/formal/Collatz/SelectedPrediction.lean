module

public import Collatz.SelectedScore
public import Collatz.LinearBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Prediction losses on selected samples

Compare predictions on a selected sample against probabilities
computed before selection. The ratio inequality costs at most one nat
per split, regardless of the probability of selecting a history.
-/

@[expose] public section
noncomputable section
namespace ObservedEntropy
open Real

/-- A competing positive prediction can beat the original by at most
its mass in weighted log loss. The case of a zero atom is included. -/
theorem selected_loss {v p d a b : ℝ} (hv : 0 ≤ v) (le : v ≤ p) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (live : 0 < p → 0 < d ∧ 0 < a ∧ 0 < b) :
    v * -log (p / d) ≤ v * -log a + v * -log b + d * (a * b) := by
  rcases hv.eq_or_lt with z | z
  · simpa [← z] using mul_nonneg hd (mul_nonneg ha hb)
  have hp := z.trans_le le
  obtain ⟨x, y, w⟩ := live hp
  have t := log_le_sub_one_of_pos (div_pos (mul_pos x (mul_pos y w)) hp)
  rw [log_div (mul_pos x (mul_pos y w)).ne' hp.ne', log_mul x.ne' (mul_pos y w).ne',
    log_mul y.ne' w.ne'] at t
  have u := mul_le_mul_of_nonneg_left t hv
  have l := mul_le_mul_of_nonneg_right le (div_pos (mul_pos x (mul_pos y w)) hp).le
  rw [mul_div_cancel₀ _ hp.ne'] at l
  rw [log_div hp.ne' x.ne']
  linarith

/-- The selected weights v need only be dominated by the original
joint distribution. The three sums use its original predictors. -/
theorem selected_split {X Y A B C : Type*} [DecidableEq A] [DecidableEq B]
    [DecidableEq C] [Fintype C] {a : X → A} {b : Y → B} {c : X × Y → C}
    (dec : Decodes a b c) {p : X → ℝ} {q : Y → ℝ} {r v : X × Y → ℝ}
    (pr : ∀ i, 0 ≤ r i) (mr : HasSum r 1)
    (rows : ∀ x, HasSum (fun y => r (x, y)) (p x))
    (cols : ∀ y, HasSum (fun x => r (x, y)) (q y))
    (dom : ∀ i, 0 ≤ v i ∧ v i ≤ r i) {R P Q : ℝ}
    (whole : HasSum (fun i => v i * -log (given c r i)) R)
    (front : HasSum (fun i => v i * -log (given a p i.1)) P)
    (back : HasSum (fun i => v i * -log (given b q i.2)) Q) : R ≤ P + Q + 1 := by
  have pp (x : X) := (rows x).nonneg (fun _ => pr _)
  have pq (y : Y) := (cols y).nonneg (fun _ => pr _)
  have hp := (mr.prod_fiberwise rows).summable
  have hq := (((Equiv.prodComm X Y).symm.hasSum_iff.mpr mr).prod_fiberwise cols).summable
  have bound := reference_bound dec hp hq pp pq pr mr
  have pos (i : X × Y) := mul_nonneg (probability c mr pr (c i)).1
    (mul_nonneg (given_nonneg a pp i.1) (given_nonneg b pq i.2))
  apply le_trans _ (add_le_add_right (Real.tsum_le_of_sum_le pos bound) (P + Q))
  apply hasSum_le _ whole ((front.add back).add (summable_of_sum_le pos bound).hasSum)
  intro i
  apply selected_loss (dom i).1 (dom i).2 (probability c mr pr _).1
    (given_nonneg a pp _) (given_nonneg b pq _)
  intro h
  have x := h.trans_le (le_hasSum (rows i.1) i.2 (fun _ _ => pr _))
  have y := h.trans_le (le_hasSum (cols i.2) i.1 (fun _ _ => pr _))
  exact ⟨h.trans_le (dominates c mr.summable pr i),
    div_pos x (x.trans_le (dominates a hp pp _)), div_pos y (y.trans_le (dominates b hq pq _))⟩

end ObservedEntropy

namespace StationaryWords
open ObservedEntropy Real Filter Topology
variable {p q : Law}

/-- A part has the shifted law as its suffix marginal. -/
theorem Part.prefixes (h : Part p q) (hp : Stationary p) (m : ℕ) (v : List ℕ) :
    HasSum (fun u => q (Word.list m u ++ v)) (advance^[m] q v) := by
  induction m generalizing q with
  | zero =>
    change HasSum (fun _ : Unit => q ([] ++ v)) (q v)
    simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    apply sum_cols (f := fun u : ℕ × Word m => q (Word.list (m + 1) u ++ v))
      (fun _ => (h.dom _).1) _ (ih (h.shift hp))
    intro w
    exact h.left hp (Word.list m w ++ v)

variable {A : ℕ → Type} [∀ n, DecidableEq (A n)] [∀ n, Fintype (A n)]
    (a : ∀ n, Word n → A n)

/-- Log loss of a word predicted given its label, under the original p. -/
def loss (p : Law) : Score := fun n u =>
  -log (given (a n) (fun v => p (Word.list n v)) u)

omit [∀ n, Fintype (A n)] in
/-- The loss is nonnegative because a word has at most the mass of its observation. -/
theorem loss_nonneg (hp : p ∈ domain) (n : ℕ) (u : Word n) : 0 ≤ loss a p n u :=
  surprise_nonneg (a n) (Word.total (stationary hp) n).summable
    (fun _ => ((stationary hp).2.1 _).1) u

/-- Average the pointwise prediction loss over all words of a fixed length. -/
theorem loss_sum (hp : p ∈ domain) (n : ℕ) :
    HasSum (fun u => p (Word.list n u) * loss a p n u)
      (Word.joint p n - FiniteEntropy.H (dist (a n) (fun v => p (Word.list n v)))) :=
  conditional_sum (a n) (Word.total (stationary hp) n).summable
    (fun _ => ((stationary hp).2.1 _).1) (Word.summable_entropy hp n).hasSum

/-- Restrict the convergent loss sum to a selected part while keeping the base predictor. -/
theorem part_loss (hp : p ∈ domain) (h : Part p q) (n : ℕ) :
    HasSum (fun u => q (Word.list n u) * loss a p n u) (charge (loss a p) q n) :=
  (Summable.of_nonneg_of_le (fun _ => mul_nonneg (h.dom _).1 (loss_nonneg a hp _ _))
    (fun _ => mul_le_mul_of_nonneg_right (h.dom _).2 (loss_nonneg a hp _ _))
    (loss_sum a hp n).summable).hasSum

/-- Apply the selected prediction comparison after reindexing all
three expected losses by a single pair of consecutive words. -/
theorem regular_loss (hp : p ∈ domain) {r : ℝ}
    (dec : ∀ m n, Decodes (a m) (a n) (fun u => a (n + m) (Word.join m n u)))
    (lim : Tendsto (fun n : ℕ => charge (loss a p) p n / n) atTop (𝓝 r)) :
    Regular (loss a p) p r := by
  have st := stationary hp
  refine ⟨loss_nonneg a hp, ?_, fun n => (loss_sum a hp n).summable, ?_, lim⟩
  · intro u
    change Unit at u
    cases u
    change - log (p [] / (∑' v : Unit, if a 0 v = a 0 () then p [] else 0)) = 0
    simp [st.1]
  intro q h m n
  -- Turn the two consecutive segments back into one sample before scoring it.
  let e := Word.join m n
  let v (u : Word m × Word n) := q (Word.list (n + m) (e u))
  let c (u : Word m × Word n) := a (n + m) (e u)
  have eq : dist c (paired hp m n).p = dist (a (n + m)) (fun w => p (Word.list (n + m) w)) := by
    funext z
    exact e.tsum_eq (fun w => if a (n + m) w = z then p (Word.list (n + m) w) else 0)
  apply selected_split (v := v) (c := c) (dec m n) (paired hp m n).pos
    (paired hp m n).total (rows hp m n) (cols hp m n) (fun _ => h.dom _)
  · apply (e.hasSum_iff.mpr (part_loss a hp h (n + m))).congr_fun
    intro u
    unfold given
    rw [eq]
    rfl
  · apply sum_rows (fun u => mul_nonneg (h.dom _).1 (loss_nonneg a hp m u.1))
      _ (part_loss a hp h m)
    intro x
    apply ((h.extensions n (Word.list m x)).mul_right _).congr_fun
    intro y
    unfold e
    rw [Word.list_join]
  · apply sum_cols (fun u => mul_nonneg (h.dom _).1 (loss_nonneg a hp n u.2))
      _ (part_loss a hp (h.iterate st m) n)
    intro y
    apply ((h.prefixes st m (Word.list n y)).mul_right _).congr_fun
    intro x
    unfold e
    rw [Word.list_join]

/-- A trivial label gives the ordinary word information. -/
def blind (_n : ℕ) (_ : Word _n) := ()

/-- Without a side observation the limiting prediction cost is the full word rate. -/
theorem blind_regular (hp : p ∈ domain) : Regular (loss blind p) p (rate Word.joint p) := by
  apply regular_loss blind hp (fun _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩)
  apply (joint_limit hp).congr
  intro n
  have eq : charge (loss blind p) p n = Word.joint p n := by
    unfold charge
    rw [(loss_sum blind hp n).tsum_eq]
    simp [FiniteEntropy.H, ObservedEntropy.dist, blind, (Word.total (stationary hp) n).tsum_eq]
  rw [eq]

/-- With the digit label available the limiting prediction cost is the residual rate. -/
theorem digits_regular (hp : p ∈ domain) : Regular (loss digits p) p (rate residual p) := by
  apply regular_loss digits hp decodes
  apply (blocks.limit hp).congr
  intro n
  unfold charge
  rw [(loss_sum digits hp n).tsum_eq]
  rfl

/-- Average surprise of the trits on an arbitrary selection, evaluated
with the original trit probabilities. This bounds what the selected
part can contribute to conditional trit entropy. -/
theorem selected_trits (hp : p ∈ domain) (ext : Extreme domain p)
    {f : ℕ → Law} (h : ∀ n, Part p (f n)) :
    Tendsto (fun n => (∑' u, f n (Word.list n u) * -log (digitLaw p n (digits n u))) / n -
      f n [] * tritRate p) atTop (𝓝 0) := by
  have lim := ((blind_regular hp).limit hp ext h).sub ((digits_regular hp).limit hp ext h)
  rw [sub_zero] at lim
  apply lim.congr
  intro n
  have eq : (∑' u, f n (Word.list n u) * -log (digitLaw p n (digits n u))) =
      charge (loss blind p) (f n) n - charge (loss digits p) (f n) n := by
    apply HasSum.tsum_eq
    apply ((part_loss blind hp (h n) n).sub (part_loss digits hp (h n) n)).congr_fun
    intro u
    rcases ((stationary hp).2.1 (Word.list n u)).1.eq_or_lt with z | z
    · have zero := ((h n).dom (Word.list n u)).2.trans z.ge
      rw [le_antisymm zero ((h n).dom _).1]
      ring
    have d := z.trans_le (dominates (digits n) (Word.total (stationary hp) n).summable
      (fun _ => ((stationary hp).2.1 _).1) u)
    have one : dist (blind n) (fun v => p (Word.list n v)) (blind n u) = 1 := by
      simp [ObservedEntropy.dist, blind, (Word.total (stationary hp) n).tsum_eq]
    unfold loss given digitLaw
    rw [one, div_one, log_div z.ne' d.ne']
    ring
  rw [eq, sub_div, tritRate]
  ring

end StationaryWords
