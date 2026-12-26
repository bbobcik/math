module

public import Triples.Density

/-!
# First return and the eventual period (Section 7)

The first repeated value determines a periodic suffix. The distance
of that return is no larger than the distance of any later repeat.
The latter fact lets us use different error parameters for the entry
time and for the bound on the period.
-/

@[expose] public section
namespace Collatz.Triples

/-- Two exact signed steps at the same numerator have the same gap
and the same successor. Absolute values suffice for gap uniqueness. -/
theorem SignedStep.unique {z w v : ℤ} {g h : ℕ}
    (a : SignedStep z w g) (b : SignedStep z v h) : g = h ∧ w = v := by
  have eq := a.eq.symm.trans b.eq
  have mag := congrArg Int.natAbs eq
  simp only [Int.natAbs_mul,Int.natAbs_pow] at mag
  have e := exponent_unique (y := w.natAbs) (z := v.natAbs)
    (by rw [Int.natAbs_emod_two,a.odd]; rfl)
    (by rw [Int.natAbs_emod_two,b.odd]; rfl) (a := g) (b := h) mag
  subst h
  exact ⟨rfl,mul_left_cancel₀ (by positivity : (2 : ℤ)^g ≠ 0) eq⟩

/-- A deterministic sequence on the portion starting at u. -/
def Determined (z : ℕ → ℤ) (u N : ℕ) :=
  ∀ i j, u ≤ i → i < j → j < N → z i = z j → z (i+1) = z (j+1)

/-- The first return occurs at i+p. The prefix before this instant
has pairwise distinct values when counted from u. -/
structure Turn (z : ℕ → ℤ) (u N i p : ℕ) : Prop where
  start : u ≤ i
  positive : 0 < p
  stop : i+p < N
  distinct : ∀ a b, u ≤ a → a < b → b < i+p → z a ≠ z b
  repeats : ∀ t, i ≤ t → t+p ≤ N → z t = z (t+p)

variable {z : ℕ → ℤ} {u N i p : ℕ}

/-- A repeat follows within the capacity bound plus the actual
number of exceptional rows. -/
theorem first_turn {A : ℕ} {I : Finset ℕ} (d : Determined z u N)
    (small : ∀ t, u ≤ t → t < N → t ∉ I → |z t| ≤ 2^A)
    (room : u+I.card+capacity A < N) :
    ∃ i p, Turn z u N i p ∧ i+p ≤ u+I.card+capacity A := by
  classical
  have ex : ∃ j, j < N ∧ ∃ a, u ≤ a ∧ a < j ∧ z a = z j := by
    by_contra absent
    have inj : ∀ a b, u ≤ a → a < b → b < N → z a ≠ z b :=
      fun a b ha lt hb eq => absent ⟨b,hb,a,ha,lt,eq⟩
    exact (not_le.mpr room) (distinct_length inj small)
  let j := Nat.find ex
  obtain ⟨stop,a,ha,lt,eq⟩ : j < N ∧ ∃ a, u ≤ a ∧ a < j ∧ z a = z j := Nat.find_spec ex
  have inj : ∀ b c, u ≤ b → b < c → c < j → z b ≠ z c :=
    fun b c l h r e => Nat.find_min ex r ⟨by omega,b,l,h,e⟩
  have le := distinct_length inj (fun t l h => small t l (by omega))
  refine ⟨a,j-a,⟨ha,by omega,by omega,by rwa [Nat.add_sub_of_le lt.le],?_⟩,by omega⟩
  intro t lower upper
  induction t, lower using Nat.le_induction with
  | base => rwa [Nat.add_sub_of_le lt.le]
  | succ t h ih =>
    rw [show t+1+(j-a) = t+(j-a)+1 by omega]
    exact d _ _ (by omega) (by omega) (by omega) (ih (by omega))

/-- If two equal inputs were closer than one turn, move the later
one back by a turn. When both can move back, reduce both indices.
When just one can move back, both then lie in the distinct prefix. -/
theorem Turn.spacing (turn : Turn z u N i p) :
    ∀ a b, u ≤ a → a < b → b < N → z a = z b → p ≤ b-a := by
  intro a b
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    intro lo lt hi eq
    by_contra! close
    have st := turn.start
    have pos := turn.positive
    by_cases first : b < i+p
    · exact turn.distinct _ _ lo lt first eq
    have back : ∀ k, i+p ≤ k → k ≤ N → z (k-p) = z k := by
      intro k left right
      have e := turn.repeats (k-p) (by omega) (by omega)
      rwa [Nat.sub_add_cancel (by omega : p ≤ k)] at e
    have eb := back b (by omega) hi.le
    by_cases second : a < i+p
    · exact turn.distinct (b-p) a (by omega) (by omega) second (eb.trans eq.symm)
    have ea := back a (by omega) (by omega)
    have := ih (b-p) (by omega) (a-p) (by omega) (by omega) (by omega)
      (ea.trans (eq.trans eb.symm))
    omega

end Collatz.Triples
