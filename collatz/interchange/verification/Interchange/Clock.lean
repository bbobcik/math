module

public import Interchange.Statements
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! A cut separates ticks already paid for from ticks still to come.
We use concatenation on the actual paths, with no restriction on the
visitor's duration or its first descent. -/
@[expose] public section
namespace Collatz.Interchange
open InverseTree

theorem height_add (n i j : ℕ) : height n (i+j) = height (height n i) j := by
  rw [Nat.add_comm i, height, Function.iterate_add_apply]
  rfl

theorem height_succ (n i : ℕ) : height n (i+1) = tick (height n i) :=
  height_add n i 1

theorem bits_add (n i j : ℕ) : forwardBits (i+j) n =
    forwardBits i n ++ forwardBits j (height n i) := by
  induction i generalizing n with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih =>
    rw [Nat.succ_add, forwardBits_succ, ih, forwardBits_succ]
    rfl

theorem odds_add (n i j : ℕ) : odds n (i+j) = odds n i + odds (height n i) j := by
  simp only [odds, bits_add, List.count_append]

theorem odds_le (n i : ℕ) : odds n i ≤ i := by
  simpa only [odds, forwardBits_length] using List.count_le_length (a := true) (l := forwardBits i n)

theorem tick_pos {n : ℕ} (hn : 0 < n) : 0 < tick n := by
  unfold tick
  split <;> omega

theorem height_pos {n : ℕ} (hn : 0 < n) (i : ℕ) : 0 < height n i := by
  induction i with
  | zero => exact hn
  | succ i ih => rw [height_succ]; exact tick_pos ih

theorem split_word {n : ℕ} {u v : Word} : realizes n (u ++ v) ↔
    realizes n u ∧ realizes (height n u.length) v := by
  unfold realizes
  rw [List.length_append, bits_add]
  constructor
  · rintro ⟨hn,h⟩
    obtain ⟨l,r⟩ := List.append_inj h (forwardBits_length _ _)
    exact ⟨⟨hn,l⟩,height_pos hn _,r⟩
  · rintro ⟨⟨hn,h⟩,_,e⟩
    exact ⟨hn, by rw [h,e]⟩

theorem weight {n : ℕ} {w : Word} (h : realizes n w) : odds n w.length = w.count true := by
  unfold odds
  rw [h.2]

/-- At the first strictly lower site, the visitor may start at the site
itself and use no ticks. This endpoint belongs to the observation. -/
theorem descent_contact {n t : ℕ} (h : observed n t) (e : height n t < n) : contact n t :=
  ⟨h, height n t, 0, height_pos (by have := h.1; omega) _, e, rfl, Nat.zero_le _⟩

/-- After a meeting the two paths incur the very same extra cost. -/
theorem visit.extend {n t x s : ℕ} (v : visit n t x s) (k : ℕ) :
    visit n (t+k) x (s+k) := by
  obtain ⟨hp,hx,he,hb⟩ := v
  refine ⟨hp,hx,?_,?_⟩
  · rw [height_add,height_add,he]
  · rw [odds_add, odds_add, he]
    exact Nat.add_le_add_right hb _

theorem above.observes {n t : ℕ} (h : above n t) : observed n t := by
  refine ⟨h.1, fun i hi => ?_⟩
  cases i with
  | zero => exact le_rfl
  | succ i => exact (h.2 _ (Nat.succ_pos _) hi.le).le

theorem observed.earlier {n i t : ℕ} (h : observed n t) (e : i ≤ t) : observed n i :=
  ⟨h.1, fun j hj => h.2 j (hj.trans_le e)⟩

/-- Checking the last site suffices for exclusion on the whole interval. -/
theorem no_earlier {n t : ℕ} (h : observed n t) (e : ¬ contact n t) : noneThrough n t := by
  rintro i hi ⟨_,x,s,v⟩
  have v' := v.extend (t-i)
  rw [Nat.add_sub_of_le hi] at v'
  exact e ⟨h,x,_,v'⟩

theorem first_of_previous {n t : ℕ} (h : contact n (t+1)) (e : ¬ contact n t) :
    firstAt n (t+1) :=
  ⟨h, fun i hi => no_earlier (h.1.earlier (Nat.le_succ t)) e i (Nat.le_of_lt_succ hi)⟩

/-- An eligible path need not start its final climb at its own origin.
Only the duration after its last smaller value is relevant for a local
search. Its remaining odds are compared with the original budget. -/
theorem visit.lastBelow {n t x s : ℕ} (v : visit n t x s) :
    ∃ u ≤ s, height x u < n ∧ (∀ r, u < r → r ≤ s → n ≤ height x r) ∧
      visit n t (height x u) (s-u) ∧ odds x u + odds (height x u) (s-u) ≤ odds n t := by
  let P (u : ℕ) := height x u < n
  let u := Nat.findGreatest P s
  have hu : u ≤ s := Nat.findGreatest_le _
  have hx : P u := Nat.findGreatest_spec (P := P) (Nat.zero_le s) v.2.1
  have eq := height_add x u (s-u)
  have cost := odds_add x u (s-u)
  rw [Nat.add_sub_of_le hu] at eq cost
  have hb := v.2.2.2
  rw [cost] at hb
  refine ⟨u,hu,hx,?_,⟨height_pos v.1 _,hx,v.2.2.1.trans eq,by omega⟩,hb⟩
  intro r hr rs
  by_contra! h
  exact hr.not_ge (Nat.le_findGreatest (P := P) rs h)

end Collatz.Interchange
