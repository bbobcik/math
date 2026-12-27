module

public import Interchange.Clock

/-! Every finite parity record occurs. Extending by one tick requires
at most one change of representative in the previous residue class. -/
@[expose] public section
namespace Collatz.Interchange
open InverseTree

private theorem translate_tick (n d : ℕ) :
    tick (n + 2*d) = tick n + (if n%2 = 1 then 3 else 1)*d := by
  unfold tick
  split_ifs <;> omega

/-- Adding a multiple of the dyadic period preserves the bits. The
corresponding endpoint increment has an odd coefficient. -/
theorem translate (n t d : ℕ) :
    forwardBits t (n + 2^t*d) = forwardBits t n ∧
    height (n + 2^t*d) t = height n t + 3^odds n t*d := by
  induction t generalizing n d with
  | zero => simp [forwardBits, height, odds]
  | succ t ih =>
    let a := if n%2 = 1 then 3 else 1
    have e : tick (n + 2^(t+1)*d) = tick n + 2^t*(a*d) := by
      rw [show 2^(t+1)*d = 2*(2^t*d) by ring, translate_tick]
      dsimp [a]
      ring
    have h : (n + 2^(t+1)*d)%2 = n%2 := by
      rw [show 2^(t+1)*d = 2*(2^t*d) by ring]
      omega
    obtain ⟨hl,hr⟩ := ih (tick n) (a*d)
    constructor
    · rw [forwardBits_succ, forwardBits_succ,h,e,hl]
    · have ha : 3^odds n (t+1) = 3^odds (tick n) t * a := by
        by_cases hn : n%2 = 1 <;> simp [odds, forwardBits_succ, hn, a, pow_succ]
      change height (tick _) t = height (tick n) t + _
      rw [e,hr,ha,mul_assoc]

/-- Every bound admits a strictly larger realization, even when the
record already includes the three lookahead bits. -/
theorem many_all (w : Word) : many w := by
  induction w using List.reverseRecOn with
  | nil =>
    intro b
    exact ⟨b+1, Nat.lt_succ_self _, Nat.succ_pos _, rfl⟩
  | append_singleton w a ih =>
    intro b
    obtain ⟨n,hn,hp,h⟩ := ih b
    by_cases ha : decide (height n w.length % 2 = 1) = a
    · refine ⟨n, hn,hp,?_⟩
      rw [List.length_append, bits_add,h]
      exact congrArg (fun c => w ++ [c]) ha
    · obtain ⟨l,r⟩ := translate n w.length 1
      have ho : (3^odds n w.length)%2 = 1 := by rw [Nat.pow_mod]; simp
      have hh : decide (height (n + 2^w.length*1) w.length % 2 = 1) = a := by
        rw [r, mul_one]
        cases a <;> simp at ha ⊢ <;> omega
      refine ⟨n + 2^w.length*1,by omega,by omega,?_⟩
      rw [List.length_append, bits_add,l,h]
      exact congrArg (fun c => w ++ [c]) hh

/-- A common start can never give two different histories of the same
length. In particular the swap always changes the start. -/
theorem different {u v : Word} {n m : ℕ} (a : realizes n u) (b : realizes m v)
    (len : u.length = v.length) (diff : u ≠ v) : n ≠ m := by
  rintro rfl
  have ha := a.2
  rw [len,b.2] at ha
  exact diff ha.symm

end Collatz.Interchange
