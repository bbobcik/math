import Profile.Coupling
import Profile.Law

/-!
# The two marginals as literal probabilities of words

Recover individual word probabilities by integrating the indicator of
a singleton. The arithmetic check is now a direct recursive predicate.
It requires every vertex to be a unit and verifies the odd child before
dividing. The count used in the denominator is the forward set cardinality,
so this comparison also links the statistical law to the level-size theorem.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open MathFind.Bridge MathFind.Signed ApplegateLagarias Finset
open scoped Classical

/-- A pruned path written in chronological inverse order. Even the empty
word must start at a unit. The recursion explicitly checks every vertex. -/
def legal : ℤ → Word → Prop
  | x, [] => ¬3 ∣ x
  | x, false::w => ¬3 ∣ x ∧ legal (2*x) w
  | x, true::w => ¬3 ∣ x ∧ 3 ∣ 2*x-1 ∧ legal ((2*x-1)/3) w

/-- Predicate at the first vertex alone. This is used when the odd
inverse exists but leads to a forbidden endpoint. -/
theorem legal_unit {x : ℤ} {w : Word} (h : legal x w) : ¬3 ∣ x := by
  cases w with
  | nil => exact h
  | cons b w => cases b <;> exact h.1

/-- The arithmetic predicate is identical to the branch test modulo
nine once the child is required to remain in the pruned tree. -/
theorem legal_odd (x : ℤ) (w : Word) :
    legal x (true::w) ↔ (x%9 = 2 ∨ x%9 = 8) ∧ legal ((2*x-1)/3) w := by
  rw [legal]
  constructor
  · rintro ⟨_,h,hw⟩
    have hu := legal_unit hw
    exact ⟨by omega,hw⟩
  · rintro ⟨h,hw⟩
    exact ⟨by omega,by omega,hw⟩

/-- The indicator of a word, or more generally of one point of a
finite sample space. We use the same test to read a pair of words. -/
def point {α : Type} (a b : α) : ℝ := if b = a then 1 else 0

/-- Evaluate a single path by peeling off its first bit. There is only
one contribution for a legal word, even if some vertices repeat. -/
theorem pruned_point (w : Word) (x : ℤ) :
    pruned w.length x (point w) = if legal x w then q^w.length else 0 := by
  -- The two possible initial bits give disjoint word sets. For a singleton test
  -- one branch contributes zero, and the other shortens the required word.
  induction w generalizing x with
  | nil =>
    simp only [pruned,paths,point,live,legal,List.length_nil,pow_zero,ite_true,one_mul]
    split <;> simp_all
  | cons b w ih =>
    have zero (n : ℕ) (y : ℤ) : pruned n y (fun _ => 0) = 0 := by simp [pruned]
    have same (a : Bool) : (fun v => point (a::w) (a::v)) = point w := by
      funext v; simp [point]
    rw [List.length_cons, pruned_succ,pow_succ']
    cases b
    · have h : (fun v => point (false::w) (true::v)) = (fun _ => 0) := by
        funext v; simp [point]
      rw [same,h,zero,ih]
      have he : legal x (false::w) ↔ legal (2*x) w :=
        ⟨fun h => h.2, fun h => ⟨by have := legal_unit h; omega,h⟩⟩
      simp only [he,mul_zero,ite_self,add_zero,mul_ite]
    · have h : (fun v => point (true::w) (false::v)) = (fun _ => 0) := by
        funext v; simp [point]
      rw [same,h,zero,ih]
      simp only [legal_odd,mul_zero,zero_add,mul_ite]
      split_ifs <;> first | rfl | tauto

/-- The unnormalized sum divided by its mass gives one over the exact
number of leaves for every legal word, and zero otherwise. -/
theorem tree_atom {k : ℕ} (x : ℤ) (hx : ¬3 ∣ x) (w : Word) (hw : w.length = k) :
    tree k x (point w) = if legal x w then (countStar k x : ℝ)⁻¹ else 0 := by
  subst k
  change pruned _ _ _ / total _ _ = _
  rw [pruned_point,total_eq _ _ hx]
  have hq : 0 < (3/4:ℝ)^w.length := by positivity
  unfold q
  split
  · rw [div_mul_eq_div_div,div_self hq.ne',one_div]
  · rw [zero_div]

/-- Match the recursive number of successes to the ordinary list count. -/
theorem bit_count (w : Word) : ones w = w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [ones,ih]

/-- The probability of a trial word is the product of its individual
bit probabilities. No independence of the *two* words is asserted. -/
theorem trials_atom {k : ℕ} (w : Word) (hw : w.length = k) :
    trials k (point w) = (3/4:ℝ)^w.count false * (1/4:ℝ)^w.count true := by
  subst k
  change avg _ _ = _
  rw [avg_words]
  simp only [point,mul_ite,mul_one,mul_zero,sum_ite_eq',words_mem,ite_true]
  -- The upstream product mass is parameterized by length and total ones. Recover
  -- the literal numbers of true and false bits by peeling off the head.
  induction w with
  | nil => simp [unitMass, ones]
  | cons b w ih =>
    unfold unitMass at *
    cases b <;> simp only [ones,List.length_cons,List.count_cons] <;>
      simp <;> ring_nf at * <;> nlinarith

/-- Finite expectations are exactly sums of point masses. The only
inputs are linearity and support on the specified finite set. -/
theorem atomic {α : Type} {S : Set α} {E : Finite.Form α} (hp : Finite.On S E)
    (s : Finset α) (hs : ∀ a ∈ S, a ∈ s) (F : α → ℝ) :
    E F = ∑ a ∈ s, E (point a) * F a := by
  -- Expand only on the finite support. Its indicator sum need not equal F at
  -- points outside that set.
  have he : E F = E (∑ a ∈ s, F a • point a) := by
    apply hp.congr
    intro b hb
    simp [Finset.sum_apply,point,mul_ite,hs b hb]
  rw [he,map_sum]
  exact sum_congr rfl fun a _ => by rw [map_smul,smul_eq_mul,mul_comm]

/-- The bin probability as a sum over all legal words with the stated
number of ones. It is zero automatically outside [0,k]. -/
theorem bin_words (k : ℕ) (x : ℤ) (hx : ¬3 ∣ x) (m : ℕ) :
    bin k x m =
      (∑ w ∈ words k, if legal x w ∧ w.count true = m then (1:ℝ) else 0) /
        (countStar k x : ℝ) := by
  change tree k x (fun w => exactly m (ones w)) = _
  rw [atomic (tree_law _ _ hx).pos (words k) (fun _ hw => words_mem.mpr hw),sum_div]
  apply sum_congr rfl
  intro w hw
  rw [tree_atom _ hx _ (words_mem.mp hw),bit_count,exactly]
  split_ifs <;> simp_all

end Collatz.Profile
