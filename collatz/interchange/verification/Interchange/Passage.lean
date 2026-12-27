module

public import Interchange.Protection

/-! A long passage is impossible when both comparison coordinates
have at most linear size. The permissible length depends only on
the coefficient, independently of the unobserved earlier visitor path. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

/-- Every length at least J contains a complete test and leaves
room in its price bound for the specified linear growth. -/
def window (A : ℝ) (J : ℕ) :=
  ∀ l : ℕ, J ≤ l → ∃ j ≥ 2, 3*level (j+1) ≤ l ∧
    A*((l:ℝ)+1) < (3:ℝ)^level j

theorem protectedCut.noJoint {n z r : ℕ} (a : protectedCut n z)
    (p : Pair) (eq : p.n = n) (v : p.valid) (le : r ≤ z) : ¬ p.joint r := by
  subst n
  intro h
  have b := (p.visit_of_joint v h).extend (z-r)
  rw [Nat.add_sub_of_le le] at b
  exact a p.x _ 0 b.1 b.2.1 b.2.2.2 (by simp [b.2.2.1])

namespace Pair
variable (p : Pair)

theorem passage {A : ℝ} {J i L u l z : ℕ} (w : window A J)
    (s : Segment p.n i L) (safe : protectedCut p.n z) (v : p.valid)
    (a : p.present u) (lo : i ≤ u) (hi : u+l ≤ i+L) (cut : i+L ≤ z)
    (low : -2 ≤ p.k u)
    (bound : ∀ r, u ≤ r → r < u+l →
      power (p.k r) ≤ A*((l:ℝ)+1) ∧ |p.error r| ≤ A*((l:ℝ)+1)) : l < J := by
  by_contra! h
  obtain ⟨j,hj,len,room⟩ := w l h
  have pos := v.1.trans v.2.1
  apply p.escape s pos a lo hi len (by omega)
  · rw [screen_a (by omega)]
    have := level_large j
    omega
  intro r hr hr'
  obtain ⟨b,e⟩ := bound r hr hr'
  rw [ceiling,ite_eq_right (by omega)]
  refine ⟨?_,safe.noJoint p rfl v (by omega),?_⟩
  · by_contra! high
    have := power_mono high.le
    rw [power,zpow_natCast] at this
    exact (b.trans_lt room).not_ge this
  · exact (e.trans room.le).trans (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by norm_num)))

theorem suffix_error {N q e : ℕ} {w : Word} (v : p.valid)
    (a : p.present N) (r : realizes (height p.n N) (ones q ++ w)) (len : w.length ≤ e)
    (h : p.joint (N+q+w.length)) : |p.error N| ≤ (3:ℝ)^e := by
  rw [add_assoc] at h
  have eq := weight r
  rw [List.length_append,ones_len,List.count_append,ones_weight] at eq
  exact (p.terminal (e := e) v a (by omega) (p.error_joint h) h.1.le).2

end Pair

end Collatz.Interchange
