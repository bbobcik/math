module

public import Collatz.OnDigits

/-! Sums over all k-trit classes are unchanged by an affine doubling.
A complete set of (k+1)-trit classes is three copies of the k-trit sum. -/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open Finset

/-- Doubling and adding any offset permutes the residues modulo a power of three. -/
private def affinePerm (k b : ℕ) : Equiv.Perm (Fin (3^k)) := by
  let n := 3^k
  have hn : 0 < n := by dsimp [n]; positivity
  let step : Fin n → Fin n := fun i => ⟨(2*i.val+b)%n, Nat.mod_lt _ hn⟩
  have inj : Function.Injective step := by
    intro i j e
    have he : 2*i.val+b ≡ 2*j.val+b [MOD n] := by
      exact congrArg Fin.val e
    have he' : 2*i.val ≡ 2*j.val [MOD n] := Nat.ModEq.add_right_cancel' b he
    have cop : n.gcd 2 = 1 := by
      dsimp [n]
      exact (Nat.Coprime.pow_left k (by decide : Nat.Coprime 3 2))
    have he'' := Nat.ModEq.cancel_left_of_coprime cop he'
    apply Fin.ext
    simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using he''
  exact Equiv.ofBijective step ⟨inj,Finite.injective_iff_surjective.mp inj⟩

/-- Every class is attained by an odd affine input. -/
theorem reach_affine (k y : ℕ) : ∃ t : ℕ, 2*t+1 ≡ y [MOD 3^k] := by
  let n := 3^k
  have hn : 0 < n := by dsimp [n]; positivity
  let r : Fin n := ⟨y%n,Nat.mod_lt _ hn⟩
  obtain ⟨i,hi⟩ := (affinePerm k 1).surjective r
  refine ⟨i.val,?_⟩
  have he := congrArg Fin.val hi
  change (2*i.val+1)%n = y%n at he
  exact he

/-- A periodic vector has the same sum after any doubled affine reindexing. -/
theorem OnDigits.affine_sum {k : ℕ} {f : ℕ → ℝ} (h : OnDigits k f) (b : ℕ) :
    (∑ i ∈ Finset.range (3^k), f (2*i+b)) = ∑ i ∈ Finset.range (3^k), f i := by
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  calc
    (∑ i : Fin (3^k), f (2*i.val+b)) =
        ∑ i : Fin (3^k), f ((affinePerm k b i).val) := by
          apply Finset.sum_congr rfl
          intro i _
          apply h
          change (2*i.val+b)% (3^k) = ((2*i.val+b)%(3^k))%(3^k)
          simp
    _ = ∑ i : Fin (3^k), f i.val := Equiv.sum_comp (affinePerm k b) (fun i : Fin (3^k) => f i.val)

/-- Each k-trit class has exactly three representatives at the next precision. -/
theorem OnDigits.triple_sum {k : ℕ} {f : ℕ → ℝ} (h : OnDigits k f) :
    (∑ i ∈ Finset.range (3^(k+1)), f i) = 3 * ∑ i ∈ Finset.range (3^k), f i := by
  have size : 3^(k+1) = 3^k + 3^k + 3^k := by rw [pow_succ]; omega
  rw [size, Finset.sum_range_add, Finset.sum_range_add]
  have one : (∑ i ∈ Finset.range (3^k), f (3^k+i)) =
      ∑ i ∈ Finset.range (3^k), f i := by
    apply Finset.sum_congr rfl
    intro i _
    apply h
    change (3^k+i)%(3^k) = i%(3^k)
    simp
  have two : (∑ i ∈ Finset.range (3^k), f (3^k+3^k+i)) =
      ∑ i ∈ Finset.range (3^k), f i := by
    apply Finset.sum_congr rfl
    intro i _
    apply h
    change (3^k+3^k+i)%(3^k) = i%(3^k)
    simp [Nat.add_mod]
  rw [one,two]
  ring

end Collatz.InverseTree
