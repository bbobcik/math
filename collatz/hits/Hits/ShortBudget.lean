module

public import Hits.SmallTail

/-! # The short endpoint test with a split at the first small visit -/

@[expose] public section
namespace Collatz.Hits
open Triples
variable {x s : ℕ → ℕ} {N : ℕ}

theorem first_small (x : ℕ → ℕ) (N H : ℕ) :
    ∃ i ≤ N, (∀ j < i, H ≤ x j) ∧ (i = N ∨ x i < H) := by
  have ex : ∃ i, i = N ∨ x i < H := ⟨N,Or.inl rfl⟩
  exact ⟨Nat.find ex,Nat.find_min' ex (Or.inl rfl),
    fun j a => le_of_not_gt fun h => Nat.find_min ex a (.inr h),Nat.find_spec ex⟩

private def margin (n : ℕ) := decide ((54001:ℕ)^n*10045 < 18000^n*2^((3^n:ℕ).log2+1)*10000)

set_option maxHeartbeats 1000000 in
private theorem margins : (List.range 145).all (fun i => margin (i+19)) = true := by
  decide +kernel

theorem short_large (cov : Covered 0 9000) (p : Path x N) (d : Diagram x s N)
    (zero : s 0 = 0) (lo : 19 ≤ N) (hi : N ≤ 163) (large : 3077 < x N) :
    s N ≤ clock N := by
  have m := List.all_eq_true.mp margins (N-19) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo,margin,decide_eq_true_eq,← clock_eq] at m
  obtain ⟨i,h,high,endpt⟩ := first_small x N 18000
  have tail : x N*2^(s N-s i)*10000 ≤ x i*3^(N-i)*10045 := by
    rcases endpt with rfl|low
    · simp; omega
    exact (small_tail cov p d i h low).2.resolve_left large.not_ge
  have part : Diagram x s i := ⟨fun j a => d.odd j (by omega),
    fun j k a b => d.mono j k a (by omega),fun j a => d.rise j (by omega),
    fun j a => d.step j (by omega)⟩
  have pre := envelope part zero high i le_rfl
  change 18000^i*(2^s i*x i) ≤ 54001^i*x 0 at pre
  have pos : 0 < x 0 := by have := p.live 0 (by omega); omega
  have h1 : 18000^N*2^s N*10000*x 0 ≤ 54001^N*10045*x 0 := by
    calc
      _ ≤ 18000^N*2^s N*10000*x N := Nat.mul_le_mul_left _ p.endpoint
      _ = 18000^N*2^s i*(x N*2^(s N-s i)*10000) := by
        rw [show 2^s N = 2^s i * 2^(s N-s i) by rw [← pow_add,Nat.add_sub_of_le (d.mono i N h le_rfl)]]
        ring
      _ ≤ 18000^N*2^s i*(x i*3^(N-i)*10045) := Nat.mul_le_mul_left _ tail
      _ = 18000^i*(2^s i*x i)*54000^(N-i)*10045 := by
        rw [show 54000 = 18000*3 by decide,mul_pow,show 18000^N = 18000^i*18000^(N-i) by
          rw [← pow_add,Nat.add_sub_of_le h]]
        ring
      _ ≤ 54001^i*x 0*54001^(N-i)*10045 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul pre (Nat.pow_le_pow_left (by decide) _))
      _ = _ := by
        rw [show 54001^N = 54001^i*54001^(N-i) by rw [← pow_add,Nat.add_sub_of_le h]]
        ring
  have u := lt_of_le_of_lt (Nat.le_of_mul_le_mul_right h1 pos) m
  exact Nat.le_of_not_gt fun bad => u.not_ge
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bad)))

end Collatz.Hits
