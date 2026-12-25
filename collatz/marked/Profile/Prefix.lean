import Profile.Forward

/-!
# The first bits when the final depth recedes

The uniform probability on a level does not form a consistent family as
the depth varies. For example, a uniform path of length four at 1 starts
with 01 with probability 1/2. At length six that probability is 4/6.
The correct limiting probability of a fixed legal prefix uses the
profile at its *endpoint*. The formula below is obtained by counting
continuations before dividing by the total mass of the longer level.

The trial word is simpler. Its first t bits have exactly the original
product law whenever the horizon is at least t. These two prefix
calculations will identify the marginals of one infinite coupling.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile
open MathFind.Bridge Filter
open scoped Classical Topology

/-- Limit mass of an inverse cylinder. Here a cylinder is the event that
an infinite word starts with the specified finite word. The power of q
pays for the fixed steps. The quotient is the product of successive
profile ratios since the intermediate values cancel. -/
def prefixMass (x : ℤ) (w : Word) : ℝ :=
  if legal x w then q^w.length * profile (endpoint x w) / profile x else 0

/-- The remaining n steps start at the actual endpoint. A wrong bit
contributes nothing, and any nonunit encountered in the prefix kills
every continuation. We include the empty prefix and nonunit roots. -/
theorem pruned_prefix (w : Word) (x : ℤ) (n : ℕ) :
    pruned (w.length+n) x (fun v => point w (v.take w.length)) =
      if legal x w then q^w.length * total n (endpoint x w) else 0 := by
  induction w generalizing x with
  | nil =>
    simp only [List.length_nil,zero_add,List.take_zero,point,↓reduceIte,
      legal,endpoint,pow_zero,one_mul]
    by_cases h : 3 ∣ x
    · simp [h,dead n x h]
    · simp [h,total,hist]
  | cons b w ih =>
    -- The singleton test on prefixes selects at most one branch. It
    -- makes no restriction on the suffix after the specified bits.
    have match_bit (c : Bool) :
        (fun v : Word => point (c::w) ((c::v).take (w.length+1))) =
          fun v => point w (v.take w.length) := by
      funext v
      simp [point]
    have zero (y : ℤ) : pruned (w.length+n) y (fun _ => 0) = 0 := by simp [pruned]
    rw [List.length_cons, Nat.succ_add, pruned_succ, pow_succ']
    cases b
    · have off : (fun v : Word => point (false::w) ((true::v).take (w.length+1))) =
          fun _ => 0 := by funext v; simp [point]
      have h : legal x (false::w) ↔ legal (2*x) w :=
        ⟨fun h => h.2, fun h => ⟨by have := legal_unit h; omega,h⟩⟩
      rw [match_bit,off,zero,ih,h,endpoint]
      simp [mul_ite,mul_assoc]
    · have off : (fun v : Word => point (true::w) ((false::v).take (w.length+1))) =
          fun _ => 0 := by funext v; simp [point]
      rw [off,zero,match_bit,ih,legal_odd,endpoint]
      by_cases h : x%9 = 2 ∨ x%9 = 8 <;> simp [h,mul_ite,mul_assoc]

/-- At fixed prefix length the suffix length tends to infinity too.
Both masses in the quotient have limits, with a positive denominator.
The estimate at a single integer root suffices for this step. -/
theorem tree_prefix (w : Word) (x : ℤ) (hx : ¬3 ∣ x) :
    Tendsto (fun k => tree k x (fun v => point w (v.take w.length)))
      atTop (𝓝 (prefixMass x w)) := by
  obtain ⟨_,_,ha,_,hb⟩ := profile_bounds
  have hp := (ha.trans_le (hb x hx).1).ne'
  let a := fun k => if legal x w then
    q^w.length * total (k-w.length) (endpoint x w) / total k x else 0
  have h : Tendsto a atTop (𝓝 (prefixMass x w)) := by
    by_cases hw : legal x w
    · simp only [a,prefixMass,hw,↓reduceIte]
      have ht := (total_limit (endpoint x w)).comp (tendsto_sub_atTop_nat w.length)
      exact (ht.const_mul _).div (total_limit x) hp
    · simp only [a,prefixMass,hw,↓reduceIte]
      exact tendsto_const_nhds
  apply h.congr'
  filter_upwards [eventually_ge_atTop w.length] with k hk
  have he := pruned_prefix w x (k-w.length)
  rw [Nat.add_sub_of_le hk] at he
  change a k = pruned k x _ / total k x
  simp only [a,he,ite_div,zero_div]

/-- The trial marginal is unchanged by cutting a longer word. The
identity uses only that the fresh suffix has total probability one. -/
theorem trials_prefix (w : Word) {k : ℕ} (hk : w.length ≤ k) :
    trials k (fun v => point w (v.take w.length)) =
      (3/4:ℝ)^w.count false * (1/4:ℝ)^w.count true := by
  rw [← trials_atom w (k:=w.length) rfl]
  change avg k _ = avg w.length _
  conv_lhs => rw [← Nat.add_sub_of_le hk,avg_cat]
  apply avg_eqOn
  intro u hu
  have ht (v : Word) : (u++v).take w.length = u := by
    rw [← hu,List.take_append_of_le_length (le_refl _),List.take_length]
  simp_rw [ht,avg_const]

end Collatz.Profile
