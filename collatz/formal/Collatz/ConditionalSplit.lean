module

public import Collatz.MixtureEntropy
public import Collatz.WordDistribution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Splitting the information in sequential observations

Conditional entropy for sequential finite observations of countable
variables. A full label determines the first label, and after the first
symbol is given it also determines the second. The symbols themselves
may be arbitrarily dependent.
-/

@[expose] public section
noncomputable section
namespace ObservedEntropy
open Real Finset

variable {X Y A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Probability of the input conditional on its observed label. Empty
fibers receive zero mass, using real division by zero. -/
def given (a : X → A) (p : X → ℝ) (x : X) := p x / dist a p (a x)

/-- Normalizing inside a fiber preserves nonnegativity even on a zero-mass fiber. -/
theorem given_nonneg {p : X → ℝ} (a : X → A) (pos : ∀ x, 0 ≤ p x) (x : X) :
    0 ≤ given a p x :=
  div_nonneg (pos x) (tsum_nonneg fun i => by split <;> simp [pos])

/-- On any finite subset of a single fiber the conditional mass is at
most one. This includes subsets containing only zero-mass atoms. -/
theorem fiber_bound {p : X → ℝ} (a : X → A) (pos : ∀ x, 0 ≤ p x) (ok : Summable p)
    (s : Finset X) (same : ∀ x ∈ s, ∀ y ∈ s, a x = a y) :
    ∑ x ∈ s, given a p x ≤ 1 := by
  rcases s.eq_empty_or_nonempty with h|⟨y, hy⟩
  · simp [h]
  let q (x : X) := if a x = a y then p x else 0
  have eq : ∑ x ∈ s, given a p x = (∑ x ∈ s, q x) / dist a p (a y) := by
    simp only [div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun x hx => by simp [given, div_eq_mul_inv, q, same x hx y hy]
  rw [eq]
  have F : HasSum q (dist a p (a y)) := fiber a ok _
  have low (x : X) : 0 ≤ q x := by unfold q; split <;> simp [pos]
  rcases (F.nonneg low).eq_or_lt with hz | hz
  · simp [← hz]
  · exact (div_le_one hz).mpr ((F.summable.sum_le_tsum s (fun i _ => low i)).trans_eq F.tsum_eq)

/-- Sequential decoding, expressed without choosing arbitrary decoders
on impossible labels. -/
def Decodes (a : X → A) (b : Y → B) (c : X × Y → C) : Prop :=
  (∀ u v, c u = c v → a u.1 = a v.1) ∧
  ∀ x y z, c (x, y) = c (x, z) → b y = b z

variable {a : X → A} {b : Y → B} {c : X × Y → C}
  {p : X → ℝ} {q : Y → ℝ}

omit [DecidableEq C] in
/-- The product of two conditional predictors is a subprobability
on every joint-label fiber, even when that fiber is not rectangular. -/
theorem product_bound (dec : Decodes a b c) (hp : Summable p) (hq : Summable q)
    (pp : ∀ x, 0 ≤ p x) (pq : ∀ y, 0 ≤ q y)
    (s : Finset (X × Y)) (z : C) (same : ∀ u ∈ s, c u = z) :
    ∑ u ∈ s, given a p u.1 * given b q u.2 ≤ 1 := by
  classical
  -- Group by the first coordinate so the second predictor can depend on its value.
  have proj : ∀ u ∈ s, u.1 ∈ s.image Prod.fst := fun u hu => mem_image_of_mem _ hu
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) proj]
  have first : ∀ x ∈ s.image Prod.fst, ∀ y ∈ s.image Prod.fst, a x = a y := by
    rintro _ hx _ hy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    exact dec.1 u v ((same u hu).trans (same v hv).symm)
  apply le_trans _ (fiber_bound a pp hp _ first)
  apply sum_le_sum
  intro x _
  let t := s.filter (fun u => u.1 = x)
  have pair (u : X × Y) (hu : u ∈ t) : (x, u.2) = u := by
    rw [← (mem_filter.mp hu).2]
  have second : ∀ y ∈ t.image Prod.snd, ∀ v ∈ t.image Prod.snd, b y = b v := by
    rintro _ hy _ hv0
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hv0
    apply dec.2 x
    rw [pair u hu, pair v hv, same u (mem_filter.mp hu).1, same v (mem_filter.mp hv).1]
  have bound := mul_le_mul_of_nonneg_left (fiber_bound b pq hq _ second) (given_nonneg a pp x)
  rw [mul_one, sum_image, mul_sum] at bound
  · apply le_trans _ bound
    exact sum_le_sum fun u hu => by rw [(mem_filter.mp hu).2]
  · intro u hu v hv e
    exact (pair u hu).symm.trans ((congrArg (Prod.mk x) e).trans (pair v hv))

/-- Weight each fiber by the probability of observing it. This is the
comparison law used for the entropy inequality. -/
theorem reference_bound [Fintype C] (dec : Decodes a b c) (hp : Summable p)
    (hq : Summable q) (pp : ∀ x, 0 ≤ p x) (pq : ∀ y, 0 ≤ q y)
    {r : X × Y → ℝ} (pr : ∀ u, 0 ≤ r u) (mr : HasSum r 1) (s : Finset (X × Y)) :
    ∑ u ∈ s, dist c r (c u) * (given a p u.1 * given b q u.2) ≤ 1 := by
  rw [← sum_fiberwise s c]
  have total : ∑ y, dist c r y = 1 := by simpa using (total_dist c mr).tsum_eq
  apply le_trans _ total.le
  apply sum_le_sum
  intro z _
  have h := product_bound dec hp hq pp pq (s.filter fun u => c u = z) z
    (fun u hu => (mem_filter.mp hu).2)
  have bound := mul_le_mul_of_nonneg_left h (probability c mr pr z).1
  rw [mul_one, mul_sum] at bound
  apply le_trans _ bound
  exact sum_le_sum fun u hu => by rw [(mem_filter.mp hu).2]

/-- Conditional surprise is nonnegative, with a zero-mass convention. -/
theorem surprise_nonneg (a : X → A) (hp : Summable p) (pp : ∀ i, 0 ≤ p i) (x : X) :
    0 ≤ -log (given a p x) := by
  apply neg_nonneg.mpr
  apply log_nonpos (given_nonneg a pp x)
  rcases (pp x).eq_or_lt with hz | hz
  · simp [given, ← hz]
  · have le := dominates a hp pp x
    exact (div_le_one (hz.trans_le le)).mpr le

/-- Summing conditional surprise gives the difference of the entropies. -/
theorem conditional_sum [Fintype A] (a : X → A) (hp : Summable p) (pp : ∀ i, 0 ≤ p i)
    {P : ℝ} (ent : HasSum (fun i => negMulLog (p i)) P) :
    HasSum (fun x => p x * -log (given a p x)) (P - FiniteEntropy.H (dist a p)) := by
  apply (ent.sub (surprise a hp)).congr_fun
  intro i
  rcases (pp i).eq_or_lt with hz | hz
  · simp [← hz]
  · rw [given, log_div hz.ne' (hz.trans_le (dominates a hp pp i)).ne']
    simp only [negMulLog_def]
    ring

/-- The subprobability comparison allows zero reference cells only
where the true joint probability also vanishes. -/
theorem comparison {I : Type*} {r s : I → ℝ} {R S : ℝ}
    (pr : ∀ i, 0 ≤ r i) (ps : ∀ i, 0 ≤ s i) (mr : HasSum r 1)
    (bound : ∀ u : Finset I, ∑ i ∈ u, s i ≤ 1) (support : ∀ i, 0 < r i → 0 < s i)
    (ent : HasSum (fun i => negMulLog (r i)) R)
    (cross : HasSum (fun i => r i * -log (s i)) S) : R ≤ S := by
  have sm := (summable_of_sum_le ps bound).hasSum
  have le : R ≤ (∑' i, s i) - 1 + S := by
    apply hasSum_le _ ent ((sm.sub mr).add cross)
    intro i
    rcases (pr i).eq_or_lt with z | z
    · simpa [← z] using ps i
    by_cases e : r i = s i
    · simp [e, negMulLog_def]
    have l := FiniteEntropy.strict_loss z.le (support i z) e
    unfold FiniteEntropy.loss at l
    linarith
  linarith [Real.tsum_le_of_sum_le ps bound]

variable [Fintype A] [Fintype B] [Fintype C]

/-- Chain inequality for a dependent pair. Conditional on the full
label, first predict X from its label, then Y from the label decoded
with X. This is the entropy analogue of concatenating gap lists. -/
theorem split_entropy (dec : Decodes a b c) {r : X × Y → ℝ}
    (pr : ∀ i, 0 ≤ r i) (mr : HasSum r 1)
    (rows : ∀ x, HasSum (fun y => r (x, y)) (p x))
    (cols : ∀ y, HasSum (fun x => r (x, y)) (q y))
    {P Q R : ℝ} (ep : HasSum (fun i => negMulLog (p i)) P)
    (eq : HasSum (fun i => negMulLog (q i)) Q)
    (er : HasSum (fun i => negMulLog (r i)) R) :
    R - FiniteEntropy.H (dist c r) ≤
      (P - FiniteEntropy.H (dist a p)) + (Q - FiniteEntropy.H (dist b q)) := by
  have pp (x : X) := (rows x).nonneg (fun _ => pr _)
  have pq (y : Y) := (cols y).nonneg (fun _ => pr _)
  have hp := (mr.prod_fiberwise rows).summable
  have hq := (((Equiv.prodComm X Y).symm.hasSum_iff.mpr mr).prod_fiberwise cols).summable
  -- Sum the two marginal costs separately before combining the predictors.
  have left : HasSum (fun u => r u * -log (given a p u.1))
      (P - FiniteEntropy.H (dist a p)) :=
    StationaryWords.sum_rows (fun u => mul_nonneg (pr u) (surprise_nonneg a hp pp _))
      (fun x => (rows x).mul_right _) (conditional_sum a hp pp ep)
  have right : HasSum (fun u => r u * -log (given b q u.2))
      (Q - FiniteEntropy.H (dist b q)) :=
    StationaryWords.sum_cols (fun u => mul_nonneg (pr u) (surprise_nonneg b hq pq _))
      (fun y => (cols y).mul_right _) (conditional_sum b hq pq eq)
  have live (u : X × Y) (h : 0 < r u) :
      0 < dist c r (c u) ∧ 0 < given a p u.1 ∧ 0 < given b q u.2 := by
    have px := h.trans_le (le_hasSum (rows u.1) u.2 (fun _ _ => pr _))
    have qy := h.trans_le (le_hasSum (cols u.2) u.1 (fun _ _ => pr _))
    exact ⟨h.trans_le (dominates c mr.summable pr u),
      div_pos px (px.trans_le (dominates a hp pp _)),
      div_pos qy (qy.trans_le (dominates b hq pq _))⟩
  rw [sub_le_iff_le_add, add_comm _ (FiniteEntropy.H (dist c r))]
  apply comparison pr (fun u => mul_nonneg (probability c mr pr _).1
    (mul_nonneg (given_nonneg a pp u.1) (given_nonneg b pq u.2))) mr
    (reference_bound dec hp hq pp pq pr mr) _ er
  · apply ((surprise c mr.summable).add (left.add right)).congr_fun
    intro u
    rcases (pr u).eq_or_lt with h | h
    · simp [← h]
    obtain ⟨d, x, y⟩ := live u h
    rw [log_mul d.ne' (mul_pos x y).ne', log_mul x.ne' y.ne']
    ring
  · intro u h
    obtain ⟨d, x, y⟩ := live u h
    exact mul_pos d (mul_pos x y)

end ObservedEntropy
