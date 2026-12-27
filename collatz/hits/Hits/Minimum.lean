module

public import Hits.Visit
public import Hits.Weight
public import Hits.Recovery
public import Hits.Coverage
public import Hits.ShortBudget

/-! # The short alternatives and the minimum at all lengths -/

@[expose] public section
namespace Collatz.Hits
open Triples

variable {x s z : ℕ → ℕ} {N t : ℕ}

/-- Only the last value is needed to rule out an earlier small visit. -/
theorem Pattern.exit (f : Pattern s z t N) (d : Diagram x s N)
    (p : Path x N) (len : 42 ≤ N-t) : 827370449 < x N := by
  have eq := f.transport d t le_rfl (by omega)
  let m := 3^(N-t)
  have e : z N ≡ 5*x N [MOD m] := by
    apply Nat.ModEq.cancel_left_of_coprime (((show Nat.Coprime 3 2 by decide).pow_left
      (N-t)).pow_right (s N-s t))
    change (2^(s N-s t)*z N) % m = (2^(s N-s t)*(5*x N)) % m
    change m*(5*x t)+_ = _+m*z t at eq
    simpa only [Nat.add_mul_mod_self_left, Nat.mul_add_mod_self_left] using
      congrArg (· % m) eq
  have a := f.phase N (by omega) le_rfl
  have huge : 3^42 ≤ m := Nat.pow_le_pow_right (by decide : 0 < 3) len
  have live := p.live N le_rfl
  by_contra! h
  unfold Nat.ModEq at e
  rw [Nat.mod_eq_of_lt (by omega : z N < m),Nat.mod_eq_of_lt (by omega : 5*x N < m)] at e
  omega

def ShortChecks := joint [] 89 = true

theorem short_path (checks : ShortChecks) (est : Estimates N) (p : Path x N)
    (lo : 19 ≤ N) (hi : N ≤ 500) : target N ≤ count x 49 N := by
  classical
  by_contra! bad
  obtain ⟨y,s,same,d,zero⟩ := extend p 10
  have yp : Path y N := by
    refine ⟨d.odd 0 (by omega),fun i hi => by rw [same i hi]; exact p.live i hi,?_,?_⟩
    · intro i hi
      rw [same i hi.le,same (i+1) hi]
      exact p.step i hi
    rw [same 0 (by omega),same N le_rfl]
    exact p.endpoint
  rw [← same_count same 49] at bad
  obtain ⟨le,nn⟩ := est y s d zero yp bad.le
  have part : Diagram y s N :=
    ⟨fun i a => d.odd i (by omega),fun i j a b => d.mono i j a (by omega),
      fun i a => d.rise i (by omega),fun i a => d.step i (by omega)⟩
  by_cases found : ∃ t, t+42 ≤ N ∧ MatchAt s t
  · obtain ⟨t,len,q,ph,h⟩ := found
    have r := persist le nn len ph h
    have big := (r.pattern (by omega)).exit part yp (by omega)
    have high : ∀ i < N, 131072 ≤ y i :=
      fun i a => le_of_not_gt fun low => big.not_ge (visit17 yp a low)
    have budget := short_budget part zero (by omega) (.inr ⟨rfl,hi⟩) high yp.endpoint
    have cut := le.cut q t N ph (by omega) le_rfl (fun i a b => r.gap i a (by omega))
    exact bad.ne (squeeze (by omega) le_rfl bad.le budget cut).1
  push Not at found
  have free := le.free N le_rfl found
  have upper := le.four 0 N (by omega) le_rfl
  have e : score y s 0 = 0 := by simp [score,zero,count]
  have len := short_without_match (by omega) le_rfl bad.le nn (by omega) free
  have large : 3077 < y N := lt_of_not_ge fun h =>
    bad.not_ge (recovery_bound recovery_coverage yp lo len (yp.endpoint.trans h))
  have budget := short_large tail_coverage yp part zero lo len large
  apply bad.not_ge
  by_cases l : N ≤ 123
  · exact join_bound checks part zero lo l budget (fun t _ => found t)
  apply weight_test (by omega) budget
  unfold weight score at *
  omega

theorem minimum_of_checks (checks : ShortChecks) (est : Estimates N) (lo : 19 ≤ N)
    (K : ℕ) (wide : 49 ≤ K) :
    IsLeast {f | ∃ x, Path x N ∧ count x K N = f} (target N) := by
  rcases le_total 500 N with long|short
  · exact long_minimum est long K wide
  obtain ⟨x,exc,_,_,hits⟩ := attainment N K 0 (by omega) (by omega)
  refine ⟨⟨x,of_excursion exc,hits⟩,?_⟩
  rintro f ⟨y,p,rfl⟩
  exact (short_path checks est p lo short).trans (mono y N wide)

end Collatz.Hits
