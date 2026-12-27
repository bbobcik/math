module

public import Interchange.Force

/-! The two fixed runs after the opening. The second ends with the
divisibility needed on entry to the bounded history. Only two
original zeros can reduce the gap before that entry. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

def prepare (P Q : ℕ) := crest (P+1) ++ crest Q

theorem prep_length (P Q : ℕ) : (prepare P Q).length = P+Q+3 := by
  simp [prepare]; omega

theorem prep_count (P Q : ℕ) : (prepare P Q).count true = P+Q+1 := by
  simp [prepare]; omega

def forces (P : ℕ) :=
  ∀ k : ℤ, 0 < k → k ≤ ↑(threshold+2:ℕ) →
    ↑(threshold+2:ℕ) < ((Trial.mk k 0).advance (crest (P+1))).k

theorem prep_exists : ∃ P ≥ 2, forces P := Trial.common_length (threshold+2)

theorem run_end {n q : ℕ} (a : realizes n (ones q)) : 3^q ∣ height n q+1 :=
  ((show Nat.Coprime 3 2 by decide).pow q q).dvd_of_dvd_mul_left ⟨_,run_eq a⟩

theorem prep_end {n P Q : ℕ} (a : realizes n (prepare P Q)) (hq : threshold ≤ Q) :
    3^threshold ∣ height n (P+Q+3)+1 := by
  have b := (split_word.mp (split_word.mp a).2).2
  rw [← height_add,crest_length,zeros_len] at b
  have d := run_end b
  rw [← height_add,show P+1+1+1+Q=P+Q+3 by omega] at d
  exact dvd_trans (pow_dvd_pow _ hq) d

theorem small_prices {m d H : ℕ} (big : 3*d+2*H ≤ m) :
    2^(2*m)*H^2 ≤ 8^(m-d) ∧ 2^m*H ≤ 3^(m-d) := by
  have h : 2^(2*m)*H^2 ≤ 8^(m-d) := by
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := H)).le 2)).trans
    rw [← pow_mul,← pow_add,show 8 = 2^3 by rfl,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨h,?_⟩
  have e := h.trans (Nat.pow_le_pow_left (by decide : 8 ≤ 3^2) (m-d))
  rw [← pow_mul 3, Nat.mul_comm 2 m, Nat.mul_comm 2 (m-d),pow_mul 3] at e
  rw [pow_mul 2,← mul_pow] at e
  exact le_of_not_gt fun l => (Nat.pow_lt_pow_left l (by decide : 2 ≠ 0)).not_ge e

theorem crude_ratio {n i j r : ℕ} (lo : i ≤ j) (hi : j ≤ i+r) :
    gain n i ≤ 2^r*gain n j := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [gain_add,mul_left_comm]
  apply le_mul_of_one_le_right (gain_pos _ _).le
  rw [gain,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : s ≤ r)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))

namespace Pair
variable (p : Pair)

theorem zero_limit {i j : ℕ} (a : p.present i) (le : i ≤ j) :
    p.k i ≤ p.k j + ↑(j-i : ℕ) - ((odds p.n j:ℤ)-odds p.n i) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le le
  have h := odds_le (height p.x (p.clock i)) l
  unfold k
  rw [p.clock_add a,odds_add p.x]
  omega

theorem prep_cap {m P Q : ℕ} (b : realizes (height p.n m) (prepare P Q))
    {u : ℕ} (a : p.present u) (lo : m ≤ u) (hi : u ≤ m+(P+Q+3)) :
    p.k u ≤ p.k (m+(P+Q+3))+2 := by
  have e := weight b
  rw [prep_length,prep_count] at e
  have x := odds_add p.n m (P+Q+3)
  have f := odds_add p.n m (u-m)
  rw [Nat.add_sub_of_le lo] at f
  have small := odds_le (height p.n m) (u-m)
  have z := p.zero_limit a hi
  omega

theorem cannot_match {m P Q : ℕ} (b : realizes (height p.n m) (prepare P Q))
    (force : forces P) (a : p.present m) (limit : p.k (m+(P+Q+3)) < threshold)
    (match0 : p.error m = 0) (pos : 0 < p.k m) : False := by
  have bound := p.prep_cap b a le_rfl (by omega)
  have result := force _ pos (by omega)
  have zero : (p.pairAt m).z = 0 := by
    have e := p.error_eq m
    rw [match0,mul_zero] at e
    exact_mod_cast e
  have pair : p.pairAt m = Trial.mk (p.k m) 0 := by rw [← zero]; rfl
  have bits := (split_word.mp b).1.2
  rw [← pair,← bits,p.advance a,crest_length] at result
  change ↑(threshold+2:ℕ) < p.k (m+(P+1+1)) at result
  have h := p.prep_cap b (p.later a (Nat.le_add_right m (P+1+1))) (by omega) (by omega)
  omega

end Pair
end Collatz.Interchange
