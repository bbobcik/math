module

public import Collatz.Information
public import Collatz.WordSplit
import Mathlib.Tactic.Linarith

/-!
# Joint laws of a prefix and its continuation

The joint experiment on an initial word of length m and a suffix
of length n. The total is written n+m to match the recursive join.
All observations here use the same probability space.
-/

@[expose] public section
noncomputable section
namespace Information.Sample
open ObservedEntropy StationaryWords

/-- Summing a statistic over a product by rows gives the same
distribution as first forgetting the second coordinate. -/
theorem first_dist {X Y A : Type*} [DecidableEq A] (s : Information.Sample (X × Y))
    {p : X → ℝ} (rows : ∀ x, HasSum (fun y => s.p (x, y)) (p x)) (a : X → A) :
    dist (fun u => a u.1) s.p = dist a p := by
  funext i
  have mass := s.total.prod_fiberwise rows
  apply (fiber _ s.total.summable _).unique
  apply sum_rows _ _ (fiber a mass.summable i)
  · intro u; split <;> simp [s.pos]
  intro x
  by_cases e : a x = i
  · simpa only [e, ↓reduceIte] using rows x
  simp [e]

/-- Compute a suffix observation directly from the second marginal. -/
theorem second_dist {X Y A : Type*} [DecidableEq A] (s : Information.Sample (X × Y))
    {p : Y → ℝ} (cols : ∀ y, HasSum (fun x => s.p (x, y)) (p y)) (a : Y → A) :
    dist (fun u => a u.2) s.p = dist a p := by
  funext i
  have mass := ((Equiv.prodComm X Y).symm.hasSum_iff.mpr s.total).prod_fiberwise cols
  apply (fiber _ s.total.summable _).unique
  apply sum_cols _ _ (fiber a mass.summable i)
  · intro u; split <;> simp [s.pos]
  intro y
  by_cases e : a y = i
  · simpa only [e, ↓reduceIte] using cols y
  simp [e]

end Information.Sample

namespace StationaryWords
open Information ObservedEntropy
open scoped Classical

variable {p : Law} (hp : p ∈ domain) (m n : ℕ)

/-- Joint probabilities of consecutive gap lists. -/
def paired (hp : p ∈ domain) (m n : ℕ) : Sample (Word m × Word n) where
  p u := p (Word.list (n + m) (Word.join m n u))
  pos _ := ((stationary hp).2.1 _).1
  total := (Word.join m n).hasSum_iff.mpr (Word.total (stationary hp) _)
  finite := ((Word.join m n).hasSum_iff.mpr (Word.summable_entropy hp (n + m)).hasSum).summable

/-- The trits at the original position, including n additional trits. -/
def fullLabel (m n : ℕ) (u : Word m × Word n) := digits (n + m) (Word.join m n u)

/-- Summing over continuations leaves the prescribed prefix probability. -/
theorem rows (x : Word m) :
    HasSum (fun y => (paired hp m n).p (x, y)) (p (Word.list m x)) := by
  simpa only [paired, Word.list_join] using Word.extensions (stationary hp) n (Word.list m x)

/-- Stationarity recovers the suffix probability after summing over prefixes. -/
theorem cols (y : Word n) :
    HasSum (fun x => (paired hp m n).p (x, y)) (p (Word.list n y)) := by
  simpa only [paired, Word.list_join] using Word.prefixes (stationary hp) m (Word.list n y)

/-- The front observation has the entropy of an ordinary m-gap window. -/
theorem front_entropy : (paired hp m n).H Prod.fst = Word.joint p m := by
  have e : dist Prod.fst (paired hp m n).p = fun x => p (Word.list m x) := by
    apply ((paired hp m n).first_dist (rows hp m n) id).trans
    funext x
    simp [ObservedEntropy.dist]
  rw [← ((paired hp m n).output Prod.fst).tsum_eq, e]
  rfl

/-- The back observation has the entropy of an ordinary n-gap window. -/
theorem back_entropy : (paired hp m n).H Prod.snd = Word.joint p n := by
  have e : dist Prod.snd (paired hp m n).p = fun y => p (Word.list n y) := by
    apply ((paired hp m n).second_dist (cols hp m n) id).trans
    funext x
    simp [ObservedEntropy.dist]
  rw [← ((paired hp m n).output Prod.snd).tsum_eq, e]
  rfl

/-- Splitting at a fixed position loses no information about the full word. -/
theorem pair_entropy : (paired hp m n).H id = Word.joint p (n + m) := by
  rw [Sample.injective _ _ Function.injective_id]
  exact (Word.join m n).tsum_eq (fun u => Real.negMulLog (p (Word.list (n + m) u)))

/-- The joint sample gives the same digit entropy as encoding the unsplit word. -/
theorem full_entropy : (paired hp m n).H (fullLabel m n) = FiniteEntropy.H (digitLaw p (n + m)) :=
    by
  have eq : dist (fullLabel m n) (paired hp m n).p = digitLaw p (n + m) := by
    funext z
    exact (Word.join m n).tsum_eq (fun u => if digits (n + m) u = z then p (Word.list (n + m) u)
        else 0)
  rw [Sample.finite_label, eq]

/-- Joint entropy is subadditive without any independence assumption. -/
theorem joint_sub (hp : p ∈ domain) : Subadditive (Word.joint p) := by
  intro n m
  rw [← pair_entropy hp m n, ← front_entropy hp m n, ← back_entropy hp m n, add_comm]
  exact Sample.pair_le _ _ _ _ fun _ _ => Prod.ext

/-- Information about the prefix supplied by n additional trits,
after the m initial trits are known. -/
def extra (hp : p ∈ domain) (m n : ℕ) :=
  residual p m + FiniteEntropy.H (digitLaw p (n + m)) -
    (paired hp m n).H (fun u => (u.1, fullLabel m n u))

/-- The extra information fits inside the defect of subadditivity
of the residual. This finite identity avoids infinite conditioning. -/
theorem extra_bounds : 0 ≤ extra hp m n ∧
    extra hp m n ≤ residual p m + residual p n - residual p (n + m) := by
  let s := paired hp m n
  -- Keep the prefix itself available when decoding digits of the suffix.
  let both := fun u : Word m × Word n => (u.1, fullLabel m n u)
  have first : s.H (fun u => digits m u.1) = FiniteEntropy.H (digitLaw p m) := by
    rw [Sample.finite_label, s.first_dist (rows hp m n) (digits m)]
    rfl
  have last : s.H (fun u => digits n u.2) = FiniteEntropy.H (digitLaw p n) := by
    rw [Sample.finite_label, s.second_dist (cols hp m n) (digits n)]
    rfl
  have a := s.submodular Prod.fst (fullLabel m n) (fun u => digits m u.1) both
    (fun _ _ h => congrArg (digits m) h) (decodes m n).1 (fun _ _ e f => Prod.ext e f)
  have b := s.submodular both Prod.snd (fun u => digits n u.2) id
    (by
      rintro ⟨x, y⟩ ⟨z, w⟩ e
      have ex : x = z := congrArg Prod.fst e
      subst z
      exact (decodes m n).2 x y w (congrArg Prod.snd e))
    (fun _ _ h => congrArg (digits n) h)
    (fun x y h e => by have eq : x.1 = y.1 := (Prod.mk.inj h).1; exact Prod.ext eq e)
  rw [first] at a
  rw [last] at b
  unfold both s at a b
  rw [front_entropy, full_entropy] at a
  rw [pair_entropy, back_entropy] at b
  unfold extra residual
  constructor <;> linarith

end StationaryWords
