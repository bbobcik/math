module

public import Triples.Entry
import Mathlib.Tactic.Linarith

/-!
# Continuation after an inexpensive interval (Section 7)

A small representative at u controls the next 2m gaps together.
At a later row t start at the larger of the entry time and t−2m.
The uncovered part of the interval is contained in the entry block.
This prevents a single large gap from breaking the signed description.
-/

@[expose] public section
namespace Collatz.Triples

variable {x s : ℕ → ℕ} {N K m a : ℕ}

/-- Division sum on any short interval starting at a good row. -/
theorem Good.divisions {u t : ℕ} (h : Good (x u) (5*m) (K/2))
    (p : Diagram x s N) (wide : 256*m ≤ K) (mp : 0 < m)
    (le : u ≤ t) (time : t ≤ N) (short : t ≤ u+2*m) :
    s t-s u ≤ 25*m := by
  obtain ⟨z,small,matchAt⟩ := h
  have slice := p.slice u (t-u) (by omega)
  have f := slice.track (by simp [offsets]) small matchAt (t-u) le_rfl (by omega)
  have spent := f.spent
  rw [offsets,Nat.add_sub_of_le le] at spent
  omega

/-- Induction on time, using the start of the rolling interval
whenever that row is already covered by the induction hypothesis. -/
theorem continue_good (p : Diagram x s N) (wide : 256*m ≤ K) (mp : 0 < m)
    (entry : 2*m ≤ a) (initial : s a-s (a-2*m) ≤ K/8)
    (local_bound : ∀ t, 2*m ≤ t → t ≤ N → s t-s (t-2*m) ≤ K/8+25*m →
      Good (x t) (5*m) (K/2)) :
    ∀ t, a ≤ t → t ≤ N → Good (x t) (5*m) (K/2) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro le time
    apply local_bound t (by omega) time
    by_cases start : a = t
    · subst t
      omega
    let u := max a (t-2*m)
    have h := ih u (by unfold u; omega) (by unfold u; omega) (by unfold u; omega)
    have spent := h.divisions (t := t) p wide mp (by unfold u; omega) time
      (by unfold u; omega)
    have mono := p.mono (a-2*m) (t-2*m) (by omega) (by omega)
    rcases max_choice a (t-2*m) with e | e <;> unfold u at spent <;> rw [e] at spent <;> omega

/-- Independently recovered representatives at adjacent times satisfy
the same exact equation. The second representative is unique at the
remaining precision. -/
theorem good_step {i : ℕ} (p : Diagram x s N) (wide : 256*m ≤ K) (mp : 0 < m)
    (time : i < N) (first : Good (x i) (5*m) (K/2))
    (next : Good (x (i+1)) (5*m) (K/2)) :
    SignedStep (representative (x i) (5*m) (K/2))
      (representative (x (i+1)) (5*m) (K/2)) (s (i+1)-s i) := by
  let z := representative (x i) (5*m) (K/2)
  let w := representative (x (i+1)) (5*m) (K/2)
  have a : |z| ≤ 2^(5*m) := first.spec.1
  have b : |w| ≤ 2^(5*m) := next.spec.1
  have odd := first.spec.2.odd (by omega) (p.odd i time.le)
  have gap := first.divisions (t := i+1) p wide mp (by omega) time (by omega)
  have eq : 2^(s (i+1)-s i)*w ≡ 3*z+805 [ZMOD 2^(K/2)] :=
    (Int.ModEq.mul_left _ (Int.ModEq.symm next.spec.2)).trans (first.spec.2.raw (p.gap i time))
  refine ⟨next.spec.2.odd (by omega) (p.odd _ time),Nat.sub_pos_of_lt (p.rise i time),?_⟩
  apply Eq.symm
  apply signed_unique eq
  have low : |3*z+805| < 2^(30*m) := by
    apply (signed_growth odd).2.trans_le
    apply (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (2 : ℤ)^10)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)
  have high : |2^(s (i+1)-s i)*w| ≤ 2^(30*m) := by
    rw [abs_mul,abs_pow,abs_of_pos (by decide : (0 : ℤ) < 2)]
    apply (mul_le_mul_of_nonneg_left b (by positivity)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)
  have room : (2 : ℤ)^(30*m+1) ≤ 2^(K/2) := pow_le_pow_right₀ (by decide) (by omega)
  rw [pow_succ] at room
  exact (abs_sub _ _).trans_lt (by linarith)

end Collatz.Triples
