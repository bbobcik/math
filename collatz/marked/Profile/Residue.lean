import Profile.Suffix

/-!
# Descending from one full block of trits to a single trit

The unpruned odd child of y exists exactly for y ≡ −1 modulo 3.
We know a bound for one much finer class and all its rotations by
U = 2^d. At each precision n, a suitable power of U fixes the first n
trits and cycles through the three possible next trits. Averaging the
three finer density errors gives exactly the coarser one.

We need no orbit enumeration and no numerical evaluation of 3^d. Even
the proof that d = 2^60 works proceeds by squaring, with a symbolic
exponent until the last step. All rotations are fixed before the
uniform-in-depth estimates are invoked.
-/
set_option autoImplicit false
noncomputable section
namespace Collatz.Profile

/-- A power U^i is the identity modulo 3^n and moves the next trit.
At every unit the multiplier of 3^n in this change is again a unit. -/
def Turns (U : ℤ) (n : ℕ) : Prop :=
  ∃ i : ℕ, ∃ a : ℤ, ¬3 ∣ a ∧ U^i = 1 + 3^n*a

/-- Start at 4 = 1+3. Each squaring multiplies the coefficient of 3
by a number congruent to two, so it remains prime to three. -/
private theorem repeated_square (j : ℕ) :
    ∃ a : ℤ, ¬3 ∣ a ∧ (2:ℤ)^(2^(j+1):ℕ) = 1 + 3*a := by
  induction j with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ j ih =>
    obtain ⟨a,ha,he⟩ := ih
    refine ⟨2*a+3*a^2, by omega, ?_⟩
    rw [pow_succ (2:ℕ) (j+1), pow_mul, he]
    ring

/-- Cubing increases the precision by exactly one. This is the only
lifting fact needed for the rotation argument. -/
theorem Turns.next {U : ℤ} {n : ℕ} (ht : Turns U (n+1)) : Turns U (n+2) := by
  obtain ⟨i,a,ha,he⟩ := ht
  -- Cubing a step that is 1 modulo 3^(n+1) raises the precision once. The new
  -- coefficient is congruent to a modulo 3.
  refine ⟨i*3, a + 3*(3^n*a^2 + (3^n)^2*a^3), by omega, ?_⟩
  rw [pow_mul, he, pow_add (3:ℤ) n 2, pow_succ]
  ring

/-- Each layer admits a rotation, including the first one. -/
theorem turns_block (n : ℕ) : Turns ((2:ℤ)^(2^60:ℕ)) (n+1) := by
  induction n with
  | zero =>
    obtain ⟨a,ha,he⟩ := repeated_square 59
    exact ⟨1,a,ha,by rw [pow_one, pow_one]; exact he⟩
  | succ n ih => exact ih.next

/-- When z,t range over integers with t nonzero modulo three, the
three values z, z+t and z+2t hit zero exactly once. A multiple of
three added to the last value has no effect. -/
private theorem three_choices (z t e : ℤ) (ht : ¬3 ∣ t) (he : 3 ∣ e)
    (a : ℝ) :
    (if 3 ∣ z then a else 0) + (if 3 ∣ z+t then a else 0) +
      (if 3 ∣ z+2*t+e then a else 0) = a := by
  rcases (show z%3 = 0 ∨ z%3 = 1 ∨ z%3 = 2 by omega) with hz|hz|hz <;>
    rcases (show t%3 = 1 ∨ t%3 = 2 by omega) with h|h <;>
    split_ifs <;> first | omega | ring

/-- Passing from a divisible numerator M·z to the next precision tests
exactly the residue of the quotient z. -/
private theorem next_digit {M : ℤ} (hm : M ≠ 0) (z : ℤ) :
    M*3 ∣ M*z ↔ 3 ∣ z :=
  ⟨Int.dvd_of_mul_dvd_mul_left hm, mul_dvd_mul_left M⟩

/-- Once y matches the coarse class, the three quotients are an
arithmetic progression modulo three. If it misses, none of the finer
classes can contribute. Subtracting one in each bias preserves averaging. -/
theorem three_bias (n : ℕ) (a y : ℤ) (hn : 0 < n) (ha : ¬3 ∣ a) :
    let V : ℤ := 1 + 3^n*a
    bias n y = (1/3:ℝ) * (bias (n+1) y + bias (n+1) (V*y) + bias (n+1) (V*(V*y))) := by
  let M := (3:ℤ)^n
  let V := 1 + M*a
  have hm : M ≠ 0 := by unfold M; positivity
  have hd : 3 ∣ M := dvd_pow_self _ hn.ne'
  have e₁ : V*y+1 = y+1 + M*(a*y) := by unfold V; ring
  have e₂ : V*(V*y)+1 = y+1 + M*(2*(a*y)+M*a*(a*y)) := by unfold V; ring
  dsimp only
  unfold bias
  rw [pow_succ (3:ℤ), e₁, e₂]
  -- If the coarse test fails, every lift fails. Otherwise divide out M and check
  -- which one of the three rotated labels hits the fine class.
  by_cases h : M ∣ y+1
  · obtain ⟨z,hz⟩ := h
    have hu : ¬3 ∣ y := by
      have hy : 3 ∣ y+1 := hz.symm ▸ dvd_mul_of_dvd_left hd z
      omega
    have ht : ¬3 ∣ a*y := by
      rw [Int.dvd_iff_emod_eq_zero, Int.mul_emod]
      rcases (show a%3 = 1 ∨ a%3 = 2 by omega) with h|h <;>
        rcases (show y%3 = 1 ∨ y%3 = 2 by omega) with h'|h' <;> norm_num [h,h']
    have he := three_choices z (a*y) (M*a*(a*y)) ht
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) ((3:ℝ)^(n+1))
    have h₁ : M*z + M*(a*y) = M*(z+a*y) := (mul_add _ _ _).symm
    have h₂ : M*z + M*(2*(a*y)+M*a*(a*y)) = M*(z+2*(a*y)+M*a*(a*y)) := by ring
    rw [ite_eq_left (show (3:ℤ)^n ∣ y+1 from ⟨z,hz⟩), hz, h₁, h₂]
    dsimp only [M] at hm he ⊢
    simp only [next_digit hm]
    rw [pow_succ (3:ℝ)] at he ⊢
    linarith only [he]
  · have miss (t : ℤ) : ¬ M*3 ∣ y+1+M*t := by
      intro h'
      have hl := dvd_trans (dvd_mul_right M 3) h'
      exact h (by simpa using dvd_sub hl (dvd_mul_right M t))
    have miss₀ : ¬ M*3 ∣ y+1 := fun h' => h (dvd_trans (dvd_mul_right _ _) h')
    rw [ite_eq_right h, ite_eq_right miss₀, ite_eq_right (miss _), ite_eq_right (miss _)]
    ring

/-- A fixed triple of rotations suffices for each step down. Applying
this to every starting rotation keeps the induction hypothesis available
at the next coarser precision. -/
theorem descend {d n : ℕ} {c : ℝ} {U : ℤ} (hn : 0 < n) (ht : Turns U n)
    (h : ∀ r : ℕ, Small d c (fun y => bias (n+1) (U^r*y))) (r : ℕ) :
    Small d c (fun y => bias n (U^r*y)) := by
  obtain ⟨i,a,ha,he⟩ := ht
  -- Combine only three fixed rotations at this stage. Their error constants may
  -- differ, but each has the same decay in the depth.
  have hs := ((h r).add (h (i+r)) |>.add (h (i+(i+r)))).scale (1/3) (by norm_num)
  have heq : (fun y : ℤ => bias n (U^r*y)) =
      (fun y => (1/3:ℝ) * (bias (n+1) (U^r*y) + bias (n+1) (U^(i+r)*y) +
        bias (n+1) (U^(i+(i+r))*y))) := by
    funext y
    rw [three_bias n a _ hn ha, pow_add U i (i+r), pow_add U i r, he]
    simp only [mul_assoc]
  rw [heq]
  exact hs

/-- Only precision one is required. The offset k indexes the number
of descents already made, so the induction is finite even for 2^60. -/
theorem trit_small {d : ℕ} {B c : ℝ} (hd : 0 < d) (hB : 0 < B) (hc : 0 < c)
    (hb : BlockBound d B c) (ht : ∀ n : ℕ, Turns ((2:ℤ)^d) (n+1)) :
    Small d c (bias 1) := by
  -- The rotation r must remain arbitrary at every precision, since passing to
  -- the coarser class calls the finer bound at three different values.
  have aux (k n : ℕ) (hn : 0 < n) (he : n+k = d) (r : ℕ) :
      Small d c (fun y => bias n (((2:ℤ)^d)^r*y)) := by
    induction k generalizing n r with
    | zero =>
      rw [show n = d by omega]
      exact run_small hB hc hb r
    | succ k ih =>
      apply descend hn _ (ih (n+1) (by omega) (by omega)) r
      simpa only [Nat.sub_add_cancel hn] using ht (n-1)
  simpa only [pow_zero, one_mul] using aux (d-1) 1 (by decide) (by omega) 0

end Collatz.Profile
