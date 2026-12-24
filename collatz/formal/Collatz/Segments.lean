module

public import Collatz.HighTrits
import Mathlib.Tactic.Linarith

/-!
# Marginals of consecutive segments

Marginals of contiguous segments. A random variable realizes a
stationary word law if each tuple has its cylinder probability.
Subsegments and observations can be taken on the same sample space.
-/

@[expose] public section
noncomputable section
namespace Information.Sample
open ObservedEntropy

/-- Distribution after a second deterministic observation. -/
theorem mapped {X A B : Type} [DecidableEq A] [DecidableEq B] (s : Sample X)
    (a : X → A) (b : A → B) : dist (fun x => b (a x)) s.p = dist b (dist a s.p) := by
  funext y
  let f (z : A × X) := if b z.1 = y then (if a z.2 = z.1 then s.p z.2 else 0) else 0
  have t : HasSum f (dist (fun x => b (a x)) s.p y) := by
    apply StationaryWords.sum_cols _ _ (fiber _ s.total.summable _)
    · intro z; unfold f; split <;> [split;skip] <;> simp [s.pos]
    intro x
    apply (hasSum_ite_eq' (a x) (if b (a x) = y then s.p x else 0)).congr_fun
    intro i
    by_cases h : a x = i <;> simp [f, h]
  symm
  apply HasSum.tsum_eq
  apply t.prod_fiberwise
  intro i
  by_cases h : b i = y
  · simpa only [f, h, ↓reduceIte] using fiber a s.total.summable i
  simp [f, h]

end Information.Sample

namespace StationaryWords
open Information ObservedEntropy
open scoped Classical

variable {X : Type} {s : Sample X} {p : Law} {m n : ℕ}

/-- An observation realizes the law if each word has its prescribed probability. -/
def Realizes (s : Sample X) (p : Law) (a : X → Word m) :=
  dist a s.p = fun u => p (Word.list m u)

/-- Realizations of the same word law have the same entropy on any sample space. -/
theorem Realizes.entropy {a : X → Word m} (h : Realizes s p a) :
    s.H a = Word.joint p m := by
  rw [← (s.output a).tsum_eq, h]
  rfl

/-- Applying the digit map to a realization gives the prescribed residue distribution. -/
theorem Realizes.trits {a : X → Word m} (h : Realizes s p a) :
    dist (fun x => digits m (a x)) s.p = digitLaw p m := by
  rw [s.mapped a (digits m), h]
  rfl

/-- Split a tuple at a chosen position. -/
def front (m n : ℕ) (u : Word (n + m)) := ((Word.join m n).symm u).1

/-- Keep the final n gaps after the first m have been read. -/
def back (m n : ℕ) (u : Word (n + m)) := ((Word.join m n).symm u).2

/-- The two projections reconstruct the list in chronological order. -/
theorem word_split (u : Word (n + m)) :
    Word.list (n + m) u = Word.list m (front m n u) ++ Word.list n (back m n u) := by
  rw [← Word.list_join]
  unfold front back
  rw [Prod.mk.eta, Equiv.apply_symm_apply]

/-- The structured prefix agrees with taking the first m entries of the list. -/
theorem front_list (u : Word (n + m)) :
    Word.list m (front m n u) = (Word.list (n + m) u).take m := by
  conv => rhs; rw [word_split u]
  simp [Word.length]

/-- The structured suffix agrees with dropping the first m entries of the list. -/
theorem back_list (u : Word (n + m)) :
    Word.list n (back m n u) = (Word.list (n + m) u).drop m := by
  conv => rhs; rw [word_split u]
  simp [Word.length]

/-- Joining a sampled pair recovers the full word distribution. -/
theorem joined (hp : p ∈ domain) (m n : ℕ) :
    Realizes (paired hp m n) p (Word.join m n) := by
  funext u
  unfold ObservedEntropy.dist
  rw [← (Word.join m n).symm.tsum_eq]
  simp [paired]

/-- A cut of a realized stationary window gives realizations for both shorter lengths. -/
theorem Realizes.split (hp : p ∈ domain) {a : X → Word (n + m)} (h : Realizes s p a) :
    Realizes s p (fun x => front m n (a x)) ∧ Realizes s p (fun x => back m n (a x)) := by
  have pair : dist (fun x => (Word.join m n).symm (a x)) s.p = (paired hp m n).p := by
    rw [s.mapped a (Word.join m n).symm, h]
    funext u
    simp [ObservedEntropy.dist, Equiv.symm_apply_eq, paired]
  constructor
  · unfold Realizes front
    rw [s.mapped (fun x => (Word.join m n).symm (a x)) Prod.fst, pair]
    apply ((paired hp m n).first_dist (rows hp m n) id).trans
    funext i
    simp [ObservedEntropy.dist]
  unfold Realizes back
  rw [s.mapped (fun x => (Word.join m n).symm (a x)) Prod.snd, pair]
  apply ((paired hp m n).second_dist (cols hp m n) id).trans
  funext i
  simp [ObservedEntropy.dist]

/-- Both coordinates of the paired experiment have the original law. -/
theorem margins (hp : p ∈ domain) (m n : ℕ) :
    Realizes (paired hp m n) p Prod.fst ∧ Realizes (paired hp m n) p Prod.snd := by
  simpa only [front, back, Equiv.symm_apply_apply] using (joined hp m n).split hp

/-- Recognize a segment by its list of symbols. Length equality is
ordinary arithmetic and does not appear in the word type of the caller. -/
theorem Realizes.take {l : ℕ} (hp : p ∈ domain) {a : X → Word l}
    (h : Realizes s p a) {b : X → Word m} (fit : m ≤ l)
    (eq : ∀ x, Word.list m (b x) = (Word.list l (a x)).take m) : Realizes s p b := by
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le fit
  rw [Nat.add_comm] at e
  subst l
  have same : b = fun x => front m k (a x) := funext fun x =>
    Word.list_injective m ((eq x).trans (front_list _).symm)
  rw [same]
  exact (h.split hp).1

/-- If the suffix is split again, joining the first two pieces
gives exactly the longer initial segment. -/
theorem initial_pair (hp : p ∈ domain) (m i n : ℕ) :
    Realizes (paired hp m (n + i)) p
      (fun x => Word.join m i (x.1, front i n x.2)) := by
  apply (joined hp m (n + i)).take hp (by omega)
  intro x
  rw [Word.list_join, front_list, Word.list_join]
  rw [Nat.add_comm i m, List.take_append, Word.length]
  simp [Word.length]

/-- Reading an extra symbol after a longer past cannot increase its
conditional entropy. Both sides are compared on the same triple. -/
theorem diminishing (hp : p ∈ domain) (n : ℕ) :
    Word.joint p (n + 1 + 1) - Word.joint p (n + 1) ≤
      Word.joint p (n + 1) - Word.joint p n := by
  let s := paired hp 1 (1 + n)
  let a := fun x : Word 1 × Word (1 + n) => front n 1 x.2
  let b := fun x : Word 1 × Word (1 + n) => Word.join 1 n (x.1, a x)
  have h := s.submodular Prod.snd b a id
    (fun _ _ e => congrArg (front n 1) e)
    (fun _ _ e => (Prod.mk.inj ((Word.join 1 n).injective e)).2)
    (fun _ _ e f => Prod.ext (Prod.mk.inj ((Word.join 1 n).injective f)).1 e)
  have ha : s.H a = Word.joint p n := (((margins hp 1 (1 + n)).2.split hp).1).entropy
  have hb : s.H b = Word.joint p (n + 1) := (initial_pair hp 1 n 1).entropy
  rw [ha, hb] at h
  unfold s at h
  rw [pair_entropy, back_entropy, Nat.add_comm 1 n] at h
  linarith

open Filter Topology

/-- Each increment is at least the limiting rate. Otherwise every
later increment stays below it, contradicting the joint entropy limit. -/
theorem marginal_rate (hp : p ∈ domain) (m : ℕ) :
    rate Word.joint p ≤ Word.joint p (m + 1) - Word.joint p m := by
  let d (i : ℕ) := Word.joint p (i + 1) - Word.joint p i
  have mono : Antitone d := antitone_nat_of_succ_le (diminishing hp)
  let c := Word.joint p m - m * d m
  have line (n : ℕ) (h : m ≤ n) : Word.joint p n ≤ c + n * d m := by
    induction n, h using Nat.le_induction with
    | base => unfold c; linarith
    | succ n h ih =>
      have t := mono h
      change Word.joint p (n + 1) - Word.joint p n ≤ d m at t
      rw [Nat.cast_succ]
      linarith
  have small : Tendsto (fun n : ℕ => c / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have t := small.add (tendsto_const_nhds (x := d m))
  rw [zero_add] at t
  apply le_of_tendsto_of_tendsto (joint_limit hp) t
  filter_upwards [eventually_ge_atTop m, eventually_gt_atTop 0] with n hn pos
  have b := div_le_div_of_nonneg_right (line n hn) (Nat.cast_nonneg n)
  rwa [add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr pos.ne')] at b

/-- Extending a window by k gaps costs at least k times the limiting entropy rate. -/
theorem increment_rate (hp : p ∈ domain) (m k : ℕ) :
    k * rate Word.joint p ≤ Word.joint p (k + m) - Word.joint p m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, Nat.cast_succ]
    linarith [marginal_rate hp (k + m)]

/-- Given any preceding word, the remaining trit entropy loses
at most the residual entropy of the next k gaps. -/
theorem trit_after (hp : p ∈ domain) {a : X → Word m} {b : X → Word n}
    (hb : Realizes s p b) (ha : Realizes s p a)
    (full : Realizes s p (fun x => Word.join m n (a x, b x))) :
    n * rate Word.joint p - residual p n ≤ s.after a (fun x => digits n (b x)) := by
  have t := s.submodular (fun x => (a x, digits n (b x))) b
    (fun x => digits n (b x)) (fun x => Word.join m n (a x, b x))
    (fun _ _ h => (Prod.mk.inj h).2) (fun _ _ h => congrArg (digits n) h)
    (fun _ _ e f => congrArg (Word.join m n) (Prod.ext (Prod.mk.inj e).1 f))
  rw [full.entropy, hb.entropy, s.finite_label (fun x => digits n (b x)), hb.trits] at t
  unfold Sample.after residual
  rw [ha.entropy]
  linarith [increment_rate hp m n]

end StationaryWords
