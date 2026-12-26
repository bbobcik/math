module

public import Triples.Pullback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reconstructing the negative history (Section 8)

After M every observed row agrees with the optimal cycle. Before M
we apply the denominator test backwards. The depth H is chosen once
for the whole interval, with a bound depending only on M.
-/

@[expose] public section
namespace Collatz.Triples
open Grid

/-- Remove the factor 35 from a negative cycle numerator to work with denominator 23.
-/
def magnitude (j : ℕ) := (negRow j).z.natAbs/35

/-- The cycle supplies bounded eligible starting values for the backward construction.
Restoring the sign and factor recovers each original numerator. -/
theorem mag_facts (j : ℕ) : Eligible (magnitude j) ∧ magnitude j ≤ 15497 ∧
    (negRow j).z = -35*(magnitude j : ℤ) := by
  have check : ∀ i : Fin 12, (magnitude i)%2 = 1 ∧ neg23.admits (magnitude i) = true ∧
      magnitude i ≤ 15497 ∧ (negRow i).z = -35*(magnitude i : ℤ) := by decide +kernel
  obtain ⟨odd,mask,low,eq⟩ := check ⟨j%12,by omega⟩
  have e : negRow (j%12) = negRow j := by simp [negRow]
  simp only [magnitude,e] at *
  exact ⟨⟨odd,mask⟩,low,eq⟩

/-- Cancel the odd factor 35 in a congruence modulo a power of two without sacrificing
precision. -/
theorem match_magnitude {x H j : ℕ} (h : Matches x (negRow j).z H) :
    NegativeMatch x (magnitude j) H := by
  have dvd := Int.modEq_iff_dvd.mp (Int.ModEq.symm h)
  rw [(mag_facts j).2.2,show 805*(x : ℤ) - -35*(magnitude j : ℤ) =
    ↑(35*(23*x+magnitude j) : ℕ) by push_cast; ring] at dvd
  exact ((by decide : Nat.Coprime 2 35).pow_left H).dvd_of_dvd_mul_left
    (by exact_mod_cast dvd : 2^H ∣ 35*(23*x+magnitude j))

/-- A sequence of eligible magnitudes representing the inputs by negative fractions
over 23. The exact recurrence links consecutive inputs and imposes no condition on the
uncharged endpoint. -/
structure InversePath (x s a : ℕ → ℕ) (H N : ℕ) : Prop where
  eligible : ∀ t < N, Eligible (a t)
  obs : ∀ t < N, NegativeMatch (x t) (a t) H
  step : ∀ t, t+1 < N → 3*a t = 2^(s (t+1)-s t)*a (t+1)+23

/-- At each earlier index the numerator is determined by the next
one and the actual division count. -/
def rewind (s phase : ℕ → ℕ) (M t : ℕ) : ℕ :=
  if t < M then (2^(s (t+1)-s t)*rewind s phase M (t+1)+23)/3
  else magnitude (phase t)
termination_by M-t

/-- A uniform bound for M backward trials, obtained by allowing the full gap budget at
each trial and rounding the cycle bound up to 16000. -/
def radius (M : ℕ) := (2^(2*M)+23)^M*16000

/-- Extend a locked suffix backwards. The radius is fixed before choosing the
precision, so one detection bound suffices for every trial. -/
theorem history_of_lock {x s : ℕ → ℕ} {N H M K : ℕ}
    (path : Excursion x N) (d : Diagram x s N) (start : s 0 = 0)
    (room : M < N) (wide : 24 ≤ H) (size : H ≤ K)
    (detect : ∀ b ≤ radius M, score 69 (-(b : ℤ)) H ≤ 4*M+32 → 3 ∣ b ∨ 23 ∣ b)
    (lock : ∀ t, M ≤ t → t < N → OnCycle (x t) H ∧ 3*cost x K t ≤ 4*t+32) :
    ∃ a, InversePath x s a H N ∧ a 0 ≤ radius M ∧ ∃ j, a M = magnitude j := by
  have allMatches : ∀ t, M ≤ t → t < N → ∃ j, Matches (x t) (negRow j).z H :=
    fun t ht hn => (lock t ht hn).1
  choose! phase good using allMatches
  -- Choose phases on the locked suffix. Only its first magnitude is needed to start
  -- the backward recurrence.
  let a := rewind s phase M
  have later : ∀ t, M ≤ t → a t = magnitude (phase t) := by
    intro t ht
    unfold a
    rw [rewind,ite_eq_right (by omega)]
  -- After M−t backward trials allow a growth factor R for each trial. The uniform
  -- detection bound must cover the trial before division by three.
  let R := 2^(2*M)+23
  have back : ∀ t, t ≤ M → Eligible (a t) ∧ NegativeMatch (x t) (a t) H ∧
      a t ≤ R^(M-t)*16000 ∧ (t < M → 3*a t = 2^(s (t+1)-s t)*a (t+1)+23) := by
    intro t ht
    induction ht using Nat.decreasingInduction with
    | self =>
      rw [later _ le_rfl]
      have h := mag_facts (phase M)
      exact ⟨h.1,match_magnitude (good M le_rfl room),by simp; omega,by omega⟩
    | of_succ t ht ih =>
      have spent := prefix_budget path d start room.le
      have le := d.mono (t+1) M ht room.le
      have gap := d.rise t (by omega)
      have cap := (lock M le_rfl room).2
      have cmp := cost_time x K ht
      rw [cost] at cmp
      have costAt := copies_mono (x t) size
      have power : (2 : ℕ)^(s (t+1)-s t) ≤ 2^(2*M) := Nat.pow_le_pow_right (by decide) (by omega)
      have bound : 2^(s (t+1)-s t)*a (t+1)+23 ≤ R^(M-t)*16000 := by
        have u := Nat.mul_le_mul power ih.2.2.1
        rw [show M-t = M-(t+1)+1 by omega,pow_succ',mul_assoc]
        have p : 0 < R^(M-(t+1))*16000 := by unfold R; positivity
        unfold R at *
        linarith
      have big : R^(M-t)*16000 ≤ radius M :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by unfold R; positivity) (by omega))
      obtain ⟨b,hb,mb,eq⟩ := pullback detect (d.gap t (by omega)) (by omega)
        ih.1 ih.2.1 (by omega) (bound.trans big)
      have e : a t = b := by
        unfold a
        rw [rewind,ite_eq_left ht]
        unfold a at eq
        omega
      rw [e]
      exact ⟨hb,mb,by omega,fun _ => eq⟩
  -- Join the two parts at M. Classify each edge by its source, so the edge entering M
  -- uses the backward identity.
  refine ⟨a,⟨?_,?_,?_⟩,by simpa [radius,R] using (back 0 (Nat.zero_le M)).2.2.1,
    phase M,later _ le_rfl⟩
  · intro t hn
    by_cases h : M ≤ t
    · rw [later t h]; exact (mag_facts _).1
    exact (back t (by omega)).1
  · intro t hn
    by_cases h : M ≤ t
    · rw [later t h]; exact match_magnitude (good t h hn)
    exact (back t (by omega)).2.1
  · intro t hn
    by_cases h : t < M
    · exact (back t h.le).2.2.2 h
    have := d.rise t (by omega)
    obtain ⟨gap,eq,_⟩ := follow_cycle wide (d.odd _ hn.le) (by omega) (d.gap t (by omega))
      (good t (by omega) (by omega)) (good (t+1) (by omega) hn)
    have rule := (neg_checked (phase t)).2.2.2.1
    rw [eq,(mag_facts _).2.2,(mag_facts _).2.2,← gap] at rule
    rw [later t (by omega),later (t+1) (by omega)]
    zify
    linarith

end Collatz.Triples
