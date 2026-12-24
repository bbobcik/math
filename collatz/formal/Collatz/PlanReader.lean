module

public import Collatz.MenuRule
import Mathlib.Tactic.Linarith

/-!
# Reading a block one gap at a time

A gap-by-gap reader for a block rule. At the final gap of the
current plan it draws a fresh plan from the terminal root.
-/

@[expose] public section
noncomputable section
namespace Collatz.InverseTree
open FiniteMean StationaryWords GapBias High Finset
variable {m K : ℕ}

namespace Plan
variable (s : Plan m K)

/-- The next emitted label is the first unread gap of the plan. -/
def head := s.todo.head s.live

/-- Reconstruct the unread list using its guaranteed nonempty head. -/
theorem cons : s.head :: s.todo.tail = s.todo := List.cons_head_tail s.live

/-- There is always at least one transition before a fresh draw. -/
theorem positive : 0 < s.todo.length := List.length_pos_iff.mpr s.live

/-- Expose the first inverse step and the path certified for the remaining gaps. -/
theorem split : ∃ y : Root, 2 ^ (s.head + 1) * s.start.val = 1 + 3 * y.val ∧ Path y s.todo.tail
    s.stop := by
  have t := s.path
  rw [← s.cons] at t
  cases t with
  | cons e h => exact ⟨_, e, h⟩

/-- The current gap consumes its index plus one tick from the available budget. -/
theorem cost_bound : cost s.todo.tail.reverse + (s.head + 1) ≤ K := by
  have a := s.budget
  rw [← s.cons, List.reverse_cons, cost_append] at a
  simpa [cost] using a

/-- Only accessed if there is another gap before the next draw. -/
def follow : Plan m K :=
  if h : s.todo.tail ≠ [] then
    ⟨s.split.choose, s.stop, s.todo.tail, s.split.choose_spec.2, h,
      (by rw [List.length_tail]; exact (Nat.sub_le ..).trans s.length),
          (Nat.le_add_right ..).trans s.cost_bound⟩
  else s

/-- Unless the current gap is the last, there is a suffix to follow. -/
theorem tail_live (h : s.todo.length ≠ 1) : s.todo.tail ≠ [] := by
  have a := s.positive
  exact List.length_pos_iff.mp (by rw [List.length_tail]; omega)

/-- Following a plan drops one gap while preserving its endpoint. -/
theorem tail_eq (h : s.todo.length ≠ 1) : s.follow.todo = s.todo.tail ∧
    s.follow.stop = s.stop ∧ 2 ^ (s.head + 1) * s.start.val = 1 + 3 * s.follow.start.val := by
  simp only [follow, dite_eq_left (s.tail_live h), true_and]
  exact s.split.choose_spec.1

/-- On the final gap the inverse step lands directly at the recorded endpoint. -/
theorem last_eq (h : s.todo.length = 1) :
    2 ^ (s.head + 1) * s.start.val = 1 + 3 * s.stop.val := by
  obtain ⟨y, e, p⟩ := s.split
  rw [show s.todo.tail = [] from List.length_eq_zero_iff.mp (by simp [h])] at p
  cases p
  exact e

end Plan

namespace Rule
variable (R : Rule m K)

/-- Continue deterministically inside a plan and sample a new word at its boundary. -/
def step (f : Plan m K → ℝ) (s : Plan m K) :=
  if s.todo.length = 1 then R.draw f s.stop else f s.follow

/-- Drawing a fresh plan averages over the normalized menu at this root. -/
theorem draw_prob (z : Root) : Prob (fun f => R.draw f z) := by
  have h := uniform_prob (R.nonempty z)
  exact ⟨h.const, fun hf hg le => h.mono (hf.comp _) (hg.comp _) (fun w => le _),
    fun hf hg => h.add (hf.comp _) (hg.comp _), fun c _ hf => h.scale c (hf.comp _)⟩

/-- Expose the plan dynamics as a bounded reader emitting one gap per step. -/
def reader : Reader (Plan m K) K where
  act := R.step
  prob s := by
    by_cases h : s.todo.length = 1
    · simpa only [step, h, ↓reduceIte] using R.draw_prob s.stop
    simpa only [step, h, ↓reduceIte] using point s.follow
  simple {f} hf := by
    have a := R.simple_draw hf
    apply (Set.Finite.union a hf).subset
    rintro _ ⟨s, rfl⟩
    unfold step
    split
    · exact Or.inl ⟨_, rfl⟩
    exact Or.inr ⟨_, rfl⟩
  label := Plan.head
  bound s := (Nat.le_add_left _ _).trans s.cost_bound

/-- A mismatched head kills the word immediately, otherwise continue with its suffix. -/
theorem chance_step (s : Plan m K) (g : ℕ) (u : List ℕ) :
    R.reader.chance (g :: u) s =
      (if s.head = g then 1 else 0) * R.step (R.reader.chance u) s := rfl

/-- A positive menu average requires a positive contribution from some offered word. -/
theorem draw_witness {f : Plan m K → ℝ} {x : Root} (h : 0 < R.draw f x) :
    ∃ w ∈ R.menu x, 0 < f (R.start x w) := by
  by_contra! no
  exact h.not_ge (div_nonpos_of_nonpos_of_nonneg (sum_nonpos no) (Nat.cast_nonneg _))

/-- The gap at each transition determines the current low trit and
reduces the remaining precision by one. -/
theorem rooted : R.reader.Rooted (fun s => s.start.val) := by
  intro n
  induction n with
  | zero =>
    intro w s _
    apply (digits_spec ..).mpr; simp [Nat.ModEq, Nat.mod_one]
  | succ n ih =>
    rintro ⟨g, w⟩ s h
    change 0 < R.reader.chance (g :: Word.list n w) s at h
    rw [R.chance_step] at h
    split at h
    · rename_i e
      rw [one_mul, step] at h
      split at h
      · rename_i t
        obtain ⟨v, _, p⟩ := R.draw_witness h
        exact first_gap w (e ▸ s.last_eq t) (ih w _ p)
      rename_i t
      exact first_gap w (e ▸ (s.tail_eq t).2.2) (ih w _ h)
    simp at h

/-- After reading the current plan exactly, restart at its endpoint. -/
theorem restart (s : Plan m K) (u : List ℕ) :
    R.reader.chance (s.todo ++ u) s = R.draw (R.reader.chance u) s.stop := by
  rw [← s.cons, List.cons_append, R.chance_step, ite_eq_left rfl, one_mul, step]
  split
  · rename_i h
    rw [show s.todo.tail = [] from List.length_eq_zero_iff.mp (by simp [h]), List.nil_append]
  rename_i h
  rw [← (s.tail_eq h).1, restart s.follow u, (s.tail_eq h).2.1]
termination_by s.todo.length
decreasing_by rw [(s.tail_eq (by assumption)).1, List.length_tail]; have := s.positive; omega

/-- A positive chance of a long word fixes the entire pending list. -/
theorem forced (s : Plan m K) (u : List ℕ) (le : s.todo.length ≤ u.length)
    (pos : 0 < R.reader.chance u s) : u.take s.todo.length = s.todo := by
  cases u with
  | nil => simp only [List.length_nil] at le; exact (s.positive.not_ge le).elim
  | cons g u =>
    rw [R.chance_step] at pos
    split at pos
    · rename_i e
      rw [one_mul, step] at pos
      have len : s.todo.length = s.todo.tail.length + 1 := by
        rw [List.length_tail]; have := s.positive; omega
      rw [len, List.take_succ_cons, ← e]
      refine Eq.trans ?_ s.cons
      congr 1
      split at pos
      · rename_i h
        have z : s.todo.tail = [] := List.length_eq_zero_iff.mp (by simp [h])
        simp [z]
      rename_i h
      rw [← (s.tail_eq h).1]
      exact forced s.follow u (by rw [(s.tail_eq h).1]; rw [List.length_cons] at le; omega) pos
    simp at pos
termination_by s.todo.length
decreasing_by rw [(s.tail_eq (by assumption)).1, List.length_tail]; have := s.positive; omega

/-- Each complete random draw costs a factor of at least two in
the probability of matching a prescribed string. -/
theorem draw_bound (t : ℕ) (u : List ℕ) (len : m * t ≤ u.length) (x : Root) :
    R.draw (R.reader.chance u) x ≤ (1 / 2 : ℝ) ^ t := by
  -- The unread word and the current root both change at a block boundary.
  induction t generalizing u x with
  | zero =>
    rw [pow_zero]
    exact ((R.draw_prob x).bound (R.reader.simple_chance u) (R.reader.chance_bounds u)).2
  | succ t ih =>
    rw [Nat.mul_succ] at len
    by_cases h : 0 < R.draw (R.reader.chance u) x
    · obtain ⟨w, hw, p⟩ := R.draw_witness h
      have fixed (v : Word m) (hv : v ∈ R.menu x) (q : 0 < R.reader.chance u (R.start x v)) :
          u.take m = Word.list m v := by
        have a := R.forced _ _ (by rw [R.length_start]; omega) q
        rwa [R.length_start, R.list_start x hv] at a
      unfold draw uniform
      rw [sum_eq_single_of_mem w hw]
      · have e : u = (R.start x w).todo ++ u.drop m := by
          rw [R.list_start x hw, ← fixed w hw p, List.take_append_drop]
        conv_lhs => lhs; rw [e]
        rw [R.restart]
        have le := ih (u.drop m) (by rw [List.length_drop]; omega) (R.start x w).stop
        have card : (2 : ℝ) ≤ (R.menu x).card := by exact_mod_cast R.multiple x
        rw [div_le_iff₀ (by linarith : 0 < ((R.menu x).card : ℝ)), pow_succ]
        nlinarith [show 0 ≤ (1 / 2 : ℝ) ^ t by positivity]
      intro v hv ne
      exact le_antisymm (le_of_not_gt fun q =>
        ne (Word.list_injective _ ((fixed v hv q).symm.trans (fixed w hw p))))
        (R.reader.chance_bounds _ _).1
    exact (le_of_not_gt h).trans (by positivity)

open Real in
/-- Each fully constrained fresh draw costs a factor of at least two in matching
probability. -/
theorem chance_cap (t : ℕ) (w : Word (m * t)) (s : Plan m K) :
    R.reader.chance (Word.list (m * t) w) s ≤ exp (-(log 2 * t - log 2)) := by
  cases t with
  | zero =>
    simpa [exp_log (by norm_num : (0 : ℝ) < 2)] using
      ((R.reader.chance_bounds (Word.list (m * 0) w) s).2.trans (show (1 : ℝ) ≤ 2 by norm_num))
  | succ t =>
    let u := Word.list (m * (t + 1)) w
    have len : u.length = m * t + m := by rw [show u.length = _ from Word.length .., Nat.mul_succ]
    have a := s.length
    by_cases p : 0 < R.reader.chance u s
    · have e : u = s.todo ++ u.drop s.todo.length := by
        exact (List.take_append_drop s.todo.length u).symm.trans (congrArg (· ++ u.drop
            s.todo.length) (R.forced s u (by omega) p))
      change R.reader.chance u s ≤ _
      conv_lhs => rw [e]
      rw [R.restart]
      apply le_trans (R.draw_bound t _ (by rw [List.length_drop]; omega) _)
      rw [Nat.cast_succ, show - (log 2 * ((t : ℝ) + 1) - log 2) = t * (-log 2) by ring,
        exp_natCast_mul, exp_neg, exp_log (by norm_num : (0 : ℝ) < 2), one_div]
    exact (le_of_not_gt p).trans (exp_pos _).le

end Rule
end Collatz.InverseTree
