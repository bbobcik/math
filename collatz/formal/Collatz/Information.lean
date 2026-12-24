module

public import Collatz.ConditionalSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Information in observations of a discrete sample

Entropy calculus for arbitrary observations of one discrete experiment.
A label can be a word, a residue, or several observations taken together.
Using the probability of the realized fiber avoids finiteness assumptions
on the label space. All entropies are in nats.
-/

@[expose] public section
noncomputable section
namespace Information
open ObservedEntropy Real Finset

variable {X A B C D : Type*}

/-- A probability mass function of finite entropy. -/
structure Sample (X : Type*) where
  /-- Mass of each outcome. -/
  p : X → ℝ
  /-- Zero mass is allowed. -/
  pos : ∀ x, 0 ≤ p x
  /-- The masses sum to one. -/
  total : HasSum p 1
  /-- Finite entropy lets us separate information sums without subtracting infinities. -/
  finite : Summable fun x => negMulLog (p x)

/-- Equal observations of a always imply equal observations of b. -/
def Knows (a : X → A) (b : X → B) := ∀ x y, a x = a y → b x = b y

namespace Sample
open scoped Classical
variable (s : Sample X)

/-- Probability of the cell containing the realized outcome. -/
def mass [DecidableEq A] (a : X → A) (x : X) := dist a s.p (a x)

/-- Average surprise of the label observed at the sampled point. -/
def H [DecidableEq A] (a : X → A) := ∑' x, -s.p x * log (s.mass a x)

variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

/-- A positive sample witnesses positive mass of its own label, allowing logarithms. -/
theorem live (a : X → A) {x : X} (h : 0 < s.p x) : 0 < s.mass a x :=
  h.trans_le (dominates a s.total.summable s.pos x)

/-- Every coarsening has integrable surprise. -/
theorem sum (a : X → A) : HasSum (fun x => -s.p x * log (s.mass a x)) (s.H a) := by
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le _ _ s.finite
  · intro x
    have pr := probability a s.total s.pos (a x)
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (s.pos x)) (log_nonpos pr.1 pr.2)
  intro x
  rcases (s.pos x).eq_or_lt with h | h
  · simp [← h]
  exact mul_le_mul_of_nonpos_left (log_le_log h (dominates a s.total.summable s.pos x))
    (neg_nonpos.mpr h.le)

/-- For a finite label set, regroup pointwise surprise into the usual entropy sum. -/
theorem finite_label [Fintype A] (a : X → A) : s.H a = FiniteEntropy.H (dist a s.p) :=
  (s.sum a).unique (surprise a s.total.summable)

/-- A finite collection of cells in a coarser event weighs no more
than that event. Labels outside the realized support cause no problem. -/
theorem cells (a : X → A) (u : Finset A) (t : X → ℝ) {v : ℝ} (ht : HasSum t v)
    (pos : ∀ x, 0 ≤ t x) (incl : ∀ x, a x ∈ u → s.p x ≤ t x) :
    ∑ i ∈ u, dist a s.p i ≤ v := by
  apply hasSum_le _ (hasSum_sum (s := u) fun i _ => fiber a s.total.summable i) ht
  intro x
  by_cases h : a x ∈ u
  · simpa [h] using incl x h
  · simpa [h] using pos x

/-- A label determined by another cannot carry more entropy than its source. -/
theorem mono {a : X → A} {b : X → B} (h : Knows a b) : s.H b ≤ s.H a := by
  apply hasSum_le _ (s.sum b) (s.sum a)
  intro x
  rcases (s.pos x).eq_or_lt with zero | pos
  · simp [← zero]
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr pos.le)
  apply log_le_log (s.live a pos)
  apply hasSum_le _ (fiber a s.total.summable _) (fiber b s.total.summable _)
  intro y
  by_cases eq : a y = a x
  · simp [eq, h y x eq]
  · simp only [eq, ↓reduceIte]; split <;> simp [s.pos]

omit [DecidableEq A] in
/-- For a fixed value of a, a conditional prediction of b from c
spends at most one unit. Within each pair, the true conditional
probabilities given d sum to at most one. -/
theorem budget (a : X → A) (b : X → B) (c : X → C) (d : X → D)
    (ac : Knows a c) (bc : Knows b c)
    (pair : ∀ x y, a x = a y → b x = b y → d x = d y)
    (u : Finset X) (x : X) (fixA : ∀ y ∈ u, a y = a x) :
    ∑ y ∈ u, (s.mass b y / s.mass c y) * given d s.p y ≤ 1 := by
  have proj : ∀ y ∈ u, b y ∈ u.image b := fun _ hy => mem_image_of_mem _ hy
  have bound : ∑ i ∈ u.image b, dist b s.p i ≤ s.mass c x := by
    apply s.cells b _ _ (fiber c s.total.summable _)
    · intro y; split <;> simp [s.pos]
    intro y hy
    obtain ⟨z, hz, eq⟩ := mem_image.mp hy
    simp [(bc y z eq.symm).trans (ac z x (fixA z hz))]
  have prob : ∑ i ∈ u.image b, dist b s.p i / s.mass c x ≤ 1 := by
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv]
    rcases (probability c s.total s.pos (c x)).1.eq_or_lt with zero | pos
    · simp [mass, ← zero]
    exact (div_le_one pos).mpr bound
  rw [← sum_fiberwise_of_maps_to proj]
  apply le_trans _ prob
  apply sum_le_sum
  intro i _
  let v := u.filter fun y => b y = i
  have same : ∀ y ∈ v, ∀ z ∈ v, d y = d z := by
    intro y hy z hz
    obtain ⟨uy, ey⟩ := mem_filter.mp hy
    obtain ⟨uz, ez⟩ := mem_filter.mp hz
    exact pair y z ((fixA y uy).trans (fixA z uz).symm) (ey.trans ez.symm)
  have le := mul_le_mul_of_nonneg_left (fiber_bound d s.pos s.total.summable v same)
    (div_nonneg (probability b s.total s.pos i).1 (probability c s.total s.pos (c x)).1)
  rw [mul_one, mul_sum] at le
  apply le_trans _ le
  apply sum_le_sum
  intro y hy
  obtain ⟨uy, ey⟩ := mem_filter.mp hy
  unfold mass
  rw [ey, ac y x (fixA y uy)]

/-- The probability budget of a, then b conditional on c, then
the full outcome conditional on d, is at most one. -/
theorem reference (a : X → A) (b : X → B) (c : X → C) (d : X → D)
    (ac : Knows a c) (bc : Knows b c)
    (pair : ∀ x y, a x = a y → b x = b y → d x = d y) (u : Finset X) :
    ∑ y ∈ u, s.mass a y * ((s.mass b y / s.mass c y) * given d s.p y) ≤ 1 := by
  have proj : ∀ y ∈ u, a y ∈ u.image a := fun _ hy => mem_image_of_mem _ hy
  rw [← sum_fiberwise_of_maps_to proj]
  apply le_trans _ (s.cells a (u.image a) s.p s.total s.pos (fun _ _ => le_rfl))
  apply sum_le_sum
  intro i hi
  obtain ⟨x, _, rfl⟩ := mem_image.mp hi
  have le := mul_le_mul_of_nonneg_left
    (s.budget a b c d ac bc pair (u.filter fun y => a y = a x) x
      (fun _ hy => (mem_filter.mp hy).2)) (probability a s.total s.pos (a x)).1
  rw [mul_one, mul_sum] at le
  apply le_trans _ le
  exact sum_le_sum fun y hy => by unfold mass; rw [(mem_filter.mp hy).2]

/-- Entropy is submodular. Both observations determine c, and taken
together they determine d. The difference is conditional mutual
information when d records the pair. -/
theorem submodular (a : X → A) (b : X → B) (c : X → C) (d : X → D)
    (ac : Knows a c) (bc : Knows b c)
    (pair : ∀ x y, a x = a y → b x = b y → d x = d y) :
    s.H d + s.H c ≤ s.H a + s.H b := by
  have pos (x : X) (h : 0 < s.p x) : 0 < given d s.p x := div_pos h (s.live d h)
  have nonneg (x : X) := mul_nonneg (probability a s.total s.pos (a x)).1
    (mul_nonneg (div_nonneg (probability b s.total s.pos (b x)).1
      (probability c s.total s.pos (c x)).1) (given_nonneg d s.pos x))
  -- Expand the logarithm of the reference mass into summable information costs.
  have cross := (s.finite.hasSum.add ((s.sum a).add (s.sum b))).sub ((s.sum d).add (s.sum c))
  have est := comparison s.pos nonneg s.total (s.reference a b c d ac bc pair)
    (fun x h => mul_pos (s.live a h) (mul_pos (div_pos (s.live b h) (s.live c h)) (pos x h)))
    s.finite.hasSum (S := (∑' x, negMulLog (s.p x)) + (s.H a + s.H b) - (s.H d + s.H c))
  suffices (∑' x, negMulLog (s.p x)) ≤
      (∑' x, negMulLog (s.p x)) + (s.H a + s.H b) - (s.H d + s.H c) by linarith
  apply est
  apply cross.congr_fun
  intro x
  rcases (s.pos x).eq_or_lt with e | e
  · simp [← e]
  have ha := s.live a e
  have hb := s.live b e
  have hc := s.live c e
  have hd := s.live d e
  unfold mass at *
  rw [log_mul ha.ne' (mul_pos (div_pos hb hc) (pos x e)).ne',
    log_mul (div_pos hb hc).ne' (pos x e).ne', log_div hb.ne' hc.ne',
    given, log_div e.ne' hd.ne', negMulLog_def]
  ring

/-- A constant observation carries no information. -/
theorem constant : s.H (fun _ => ()) = 0 := by
  have eq (x : X) : s.mass (fun _ => ()) x = 1 := by
    simp [mass, ObservedEntropy.dist, s.total.tsum_eq]
  simp [H, eq]

/-- If two observations determine a third, their separate entropies cover its information.
-/
theorem pair_le (a : X → A) (b : X → B) (d : X → D)
    (pair : ∀ x y, a x = a y → b x = b y → d x = d y) :
    s.H d ≤ s.H a + s.H b := by
  simpa only [s.constant, add_zero] using s.submodular a b (fun _ => ()) d
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) pair

/-- An injective observation retains the full entropy. -/
theorem injective (a : X → A) (inj : Function.Injective a) :
    s.H a = ∑' x, negMulLog (s.p x) := by
  have eq (x : X) : s.mass a x = s.p x := by simp [mass, ObservedEntropy.dist, inj.eq_iff]
  simp only [H, eq, negMulLog_def]

/-- Group the expected surprise by observation. This also supplies
a summability proof for every countable output alphabet. -/
theorem output (a : X → A) : HasSum (fun i => negMulLog (dist a s.p i)) (s.H a) := by
  let f (z : A × X) := if a z.2 = z.1 then - s.p z.2 * log (s.mass a z.2) else 0
  have joint : HasSum f (s.H a) := by
    apply StationaryWords.sum_cols _ _ (s.sum a)
    · intro z
      unfold f
      split
      · have pr := probability a s.total s.pos (a z.2)
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (s.pos _)) (log_nonpos pr.1 pr.2)
      · exact le_rfl
    intro x
    exact hasSum_ite_eq' (a x) (-s.p x * log (s.mass a x))
  apply joint.prod_fiberwise
  intro i
  rw [negMulLog_def]
  apply ((fiber a s.total.summable i).neg.mul_right _).congr_fun
  intro x
  by_cases e : a x = i <;> simp [f, mass, e]

end Sample
end Information
