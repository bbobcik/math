import Profile.Mean

/-!
# Finite measures written as expectations

The application samples finite words, but the coupling construction
does not depend on their alphabet. We describe a finite measure by
its linear action on real tests. Positivity on a finite set means
that a test which is nonnegative there has nonnegative integral,
regardless of its values off the set. This simultaneously expresses
positivity and support.

The two basic operations are deterministic maps and independent
products. Working with unnormalized measures also lets us pair two
pieces of unequal size. The smaller piece determines how much can be
paired. When either piece is empty the product is the zero measure.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile.Finite
open Finset
variable {α β γ : Type}

/-- Integrate all real tests on α. Use with `On` to describe a positive
measure, and add E 1 = 1 to describe a probability. -/
abbrev Form (α : Type) := (α → ℝ) →ₗ[ℝ] ℝ

/-- Order is tested on S only. In this development S is finite whenever
a probability law is extracted or normalized. -/
def On (S : Set α) (E : Form α) : Prop :=
  ∀ F : α → ℝ, (∀ a ∈ S, 0 ≤ F a) → 0 ≤ E F

/-- Probability supported on S. -/
structure Law (S : Set α) (E : Form α) : Prop where
  pos : On S E
  unit : E 1 = 1

/-- A pointwise comparison on the support can be integrated. -/
theorem On.mono {S : Set α} {E : Form α} (h : On S E) {F G : α → ℝ}
    (he : ∀ a ∈ S, F a ≤ G a) : E F ≤ E G := by
  have hh := h (G-F) (fun a ha => sub_nonneg.mpr (he a ha))
  rwa [map_sub,sub_nonneg] at hh

/-- Values off the prescribed support can always be discarded. -/
theorem On.congr {S : Set α} {E : Form α} (h : On S E) {F G : α → ℝ}
    (he : ∀ a ∈ S, F a = G a) : E F = E G :=
  le_antisymm (h.mono fun a ha => (he a ha).le) (h.mono fun a ha => (he a ha).ge)

/-- Total mass of a positive measure is nonnegative. -/
theorem On.mass {S : Set α} {E : Form α} (h : On S E) : 0 ≤ E 1 :=
  h 1 fun _ _ => zero_le_one

/-- Pull a real factor outside the integral. The test on the left is
written pointwise to keep nested averages readable. -/
theorem scalar (P : Form α) (v : ℝ) (F : α → ℝ) :
    P (fun a => v * F a) = v * P F := P.map_smul v F

/-- The integral of a constant is that constant times the total mass. -/
theorem const (P : Form α) (v : ℝ) : P (fun _ => v) = v * P 1 := by
  simpa only [Pi.one_apply,mul_one] using scalar P v 1

/-- A positive, finitely supported measure of mass zero vanishes.
This justifies filling in an empty conditional law without division
by a positive number. -/
theorem On.empty {S : Set α} {E : Form α} (h : On S E) (hs : S.Finite)
    (he : E 1 = 0) (F : α → ℝ) : E F = 0 := by
  -- A test is bounded in absolute value on a finite support, even if it is
  -- unbounded on the ambient type. Integrating both constant bounds gives zero.
  obtain ⟨b,hb⟩ := (hs.image (fun a => |F a|)).bddAbove
  have hu (a : α) (ha : a ∈ S) : |F a| ≤ b := hb ⟨a,ha,rfl⟩
  have lo := h.mono (F:=fun _ => -b) (G:=F) (fun a ha => (abs_le.mp (hu a ha)).1)
  have hi := h.mono (F:=F) (G:=fun _ => b) (fun a ha => (abs_le.mp (hu a ha)).2)
  rw [const,he,mul_zero] at lo hi
  exact le_antisymm hi lo

/-- Deterministic image. Tests on the output are read on the input. -/
def image (P : Form α) (f : α → β) : Form β where
  toFun F := P (fun a => F (f a))
  map_add' F G := P.map_add (fun a => F (f a)) (fun a => G (f a))
  map_smul' c F := P.map_smul c (fun a => F (f a))

/-- The same deterministic map can be applied to a probability law. -/
theorem Law.image {S : Set α} {T : Set β} {P : Form α} (h : Law S P)
    (f : α → β) (hf : ∀ a ∈ S, f a ∈ T) : Law T (Finite.image P f) :=
  ⟨fun _ hF => h.pos _ fun a ha => hF _ (hf a ha), h.unit⟩

/-- Product measure. The order of evaluation is fixed to avoid any
need for infinite-dimensional interchange theorems. -/
def tensor (P : Form α) (Q : Form β) : Form (α × β) where
  toFun F := P (fun a => Q (fun b => F (a,b)))
  map_add' F G := by
    have e (a) : Q (fun b => (F+G) (a,b)) =
        Q (fun b => F (a,b)) + Q (fun b => G (a,b)) :=
      Q.map_add (fun b => F (a,b)) (fun b => G (a,b))
    simp_rw [e]
    exact P.map_add _ _
  map_smul' c F := by
    simp only [Pi.smul_apply,smul_eq_mul,scalar,RingHom.id_apply]

/-- Product integrals preserve positivity on the product support. -/
theorem On.tensor {S : Set α} {T : Set β} {P : Form α} {Q : Form β}
    (hp : On S P) (hq : On T Q) : On (S ×ˢ T) (Finite.tensor P Q) :=
  fun _ hf => hp _ fun a ha => hq _ fun b hb => hf (a,b) ⟨ha,hb⟩

/-- The first coordinate retains its law multiplied by the second mass. -/
theorem tensor_left (P : Form α) (Q : Form β) (F : α → ℝ) :
    tensor P Q (fun z => F z.1) = Q 1 * P F := by
  change P (fun a => Q (fun _ => F a)) = _
  simp_rw [const Q, mul_comm _ (Q 1)]
  exact scalar _ _ _

/-- The other marginal is obtained by integrating a constant. -/
theorem tensor_right (P : Form α) (Q : Form β) (G : β → ℝ) :
    tensor P Q (fun z => G z.2) = P 1 * Q G :=
  (const P (Q G)).trans (mul_comm _ _)

/-- Pair pieces by their product divided by the larger mass. Its mass
is the smaller one. Lean's inverse of zero is zero, as required if both
pieces are empty. No sampled pair can then come from this component. -/
def fit (P : Form α) (Q : Form β) : Form (α × β) :=
  (max (P 1) (Q 1))⁻¹ • tensor P Q

/-- The product pairing is supported wherever both pieces are supported. -/
theorem On.fit {S : Set α} {T : Set β} {P : Form α} {Q : Form β}
    (hp : On S P) (hq : On T Q) : On (S ×ˢ T) (Finite.fit P Q) := by
  intro F hF
  exact mul_nonneg (inv_nonneg.mpr (hp.mass.trans (le_max_left _ _))) (hp.tensor hq F hF)

/-- Fraction retained on one side of the pairing. -/
private theorem fraction {p q : ℝ} (hp : 0 ≤ p) (_hq : 0 ≤ q) :
    (max p q)⁻¹ * q ≤ 1 := by
  rcases (hp.trans (le_max_left p q)).eq_or_lt with he|he
  · rw [← he,inv_zero,zero_mul]; norm_num
  rw [inv_mul_le_iff₀ he,mul_one]
  exact le_max_right _ _

/-- No positive test on the first coordinate gains mass. -/
theorem fit_left {S : Set α} {T : Set β} {P : Form α} {Q : Form β}
    (hp : On S P) (hq : On T Q) (F : α → ℝ) (hf : ∀ a ∈ S, 0 ≤ F a) :
    fit P Q (fun z => F z.1) ≤ P F := by
  rw [fit,LinearMap.smul_apply,smul_eq_mul,tensor_left,← mul_assoc]
  exact mul_le_of_le_one_left (hp _ hf) (fraction hp.mass hq.mass)

/-- The same domination on the second coordinate. -/
theorem fit_right {S : Set α} {T : Set β} {P : Form α} {Q : Form β}
    (hp : On S P) (hq : On T Q) (G : β → ℝ) (hg : ∀ b ∈ T, 0 ≤ G b) :
    fit P Q (fun z => G z.2) ≤ Q G := by
  rw [fit,LinearMap.smul_apply,smul_eq_mul,tensor_right,← mul_assoc,max_comm]
  exact mul_le_of_le_one_left (hq _ hg) (fraction hq.mass hp.mass)

/-- The common amount includes the zero-mass cases. -/
theorem fit_mass {S : Set α} {T : Set β} {P : Form α} {Q : Form β}
    (hp : On S P) (hq : On T Q) : fit P Q 1 = min (P 1) (Q 1) := by
  change fit P Q (fun z => (1:α → ℝ) z.1) = _
  rw [fit,LinearMap.smul_apply,smul_eq_mul,tensor_left]
  -- When the larger mass vanishes there is no conditional distribution to
  -- choose. The zero pairing already has the desired mass.
  rcases (hp.mass.trans (le_max_left (P 1) (Q 1))).eq_or_lt with he|he
  · have hh : P 1 = 0 := le_antisymm ((le_max_left _ _).trans_eq he.symm) hp.mass
    rw [hh,min_eq_left hq.mass,mul_zero,mul_zero]
  have hm : Q 1 * P 1 = max (P 1) (Q 1) * min (P 1) (Q 1) := by
    rcases le_total (P 1) (Q 1) with h|h
    · rw [max_eq_right h,min_eq_left h]
    · rw [max_eq_left h,min_eq_right h,mul_comm]
  rw [hm, inv_mul_cancel_left₀ he.ne']

/-- If the two masses agree the product pairing leaves nothing over.
Finiteness is needed only for a zero mass. -/
theorem fit_equal {S : Set α} {T : Set β} {P : Form α} {Q : Form β}
    (hp : On S P) (hq : On T Q) (hs : S.Finite) (ht : T.Finite) (he : P 1 = Q 1) :
    (∀ F : α → ℝ, fit P Q (fun z => F z.1) = P F) ∧
    (∀ G : β → ℝ, fit P Q (fun z => G z.2) = Q G) := by
  -- The only possible division by zero occurs on an empty piece. Its integral
  -- against every test has just been proved to vanish.
  have h (z : ℝ) (hz : P 1 = 0 → z = 0) : (P 1)⁻¹ * (P 1 * z) = z := by
    by_cases h₀ : P 1 = 0
    · simp [hz h₀]
    exact inv_mul_cancel_left₀ h₀ z
  constructor
  · intro F
    rw [fit,LinearMap.smul_apply,smul_eq_mul,tensor_left,← he,max_self]
    exact h _ fun hz => hp.empty hs hz F
  · intro G
    rw [fit,LinearMap.smul_apply,smul_eq_mul,tensor_right,← he,max_self]
    exact h _ fun hz => hq.empty ht (he.symm.trans hz) G

end Collatz.Profile.Finite
