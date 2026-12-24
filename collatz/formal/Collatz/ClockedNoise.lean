module

public import Collatz.QuarterSmoothing

/-! The prediction problem for one fresh trit with the clock retained.
Revealing the two separate block times is sufficient to reconstruct
the elapsed time. The prefix still uses exactly the old signal budget. -/

@[expose] public section
noncomputable section
namespace StationaryWords.Quarter
open High Information Real TritStream Filter Topology Finset

/-- Elapsed time and all digits below the trit under test. -/
def timed {n : ℕ} (i : ℕ) (u : Word n) := (time u,lowerDigits i u)

/-- Splitting a word adds the two clocks exactly. -/
theorem time_join {m n : ℕ} (u : Word m) (v : Word n) :
    time (Word.join m n (u,v)) = time u + time v := by
  rw [time,Word.list_join,List.reverse_append,Collatz.GapBias.cost_append,Nat.add_comm]
  rfl

end StationaryWords.Quarter

namespace StationaryWords.GeometricSource
open Quarter High Information Real TritStream Filter Topology Finset
variable (G : GeometricSource)

/-- The expected squared signal conditional on both time and history.
Trit i is determined by the first i+1 gaps, numbered from zero. -/
def clockNoise (i : ℕ) := (G.sample (i+1)).strength (timed i) (digit i)

/-- The stronger signal dominates the prediction without the clock. -/
theorem noise_le_clockNoise (i : ℕ) : G.noise i ≤ G.clockNoise i := by
  rw [G.at_length (i+1) i (by omega)]
  exact (G.sample (i+1)).strength_refine _ _ _ Prod.snd (fun _ => rfl)

/-- Condition on both clocks and both lower parts. This determines
the carry and preserves independence before forgetting the split. -/
theorem clock_contraction (m i : ℕ) : G.clockNoise (m+i) ≤ G.factor m i * G.clockNoise i := by
  let n := i+1
  let u := paired G.member m n
  let e := fun x : Word m × Word n => timed (m+i) (Word.join m n x)
  let a := fun x : Word m × Word n => (block (m+i) 1 (whole x) : ZMod 3)
  let b := fun x : Word m × Word n => (record (m+i) x.1,timed i x.2)
  have ind (x : Word m) (y : Word n) : u.p (x,y) = (G.sample m).p x * (G.sample n).p y := by
    change G.law (Word.list (n+m) (Word.join m n (x,y))) = G.law _ * G.law _
    rw [Word.list_join,G.append]
  have h : G.clockNoise (m+i) = u.strength e a := by
    unfold clockNoise
    rw [show m+i+1=n+m by unfold n; omega]
    exact ((G.sample (n+m)).strength_change (timed (m+i)) (digit (m+i)) u
      (Word.join m n) (fun _ => rfl) e a (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)).symm
  have ctx : Knows b (context i) := by
    intro x y he
    simp only [b,timed,Prod.mk.injEq] at he
    exact Prod.ext he.1 he.2.2
  have enough : Knows b e := by
    intro x y he
    refine Prod.ext ?_ (known i (by unfold n; omega) x y (ctx x y he))
    change time (Word.join m n x) = time (Word.join m n y)
    rw [time_join x.1 x.2,time_join y.1 y.2]
    simp only [b,timed,record,Prod.mk.injEq] at he
    rw [he.1.1,he.2.1]
  classical
  let r := fun z => if h : ∃ x : Word m × Word n, b x = z then e h.choose else (0,0)
  have hr (x : Word m × Word n) : r (b x) = e x := by
    unfold r
    have h : ∃ y, b y = b x := ⟨x,rfl⟩
    rw [dite_eq_left h]
    exact enough _ x h.choose_spec
  rw [h]
  refine (u.strength_refine e a b r hr).trans ?_
  have eq := (G.sample m).strength_product (G.sample n) u ind (record (m+i)) (timed i)
    (nextTrit (m+i)) (digit i)
  apply le_of_eq
  refine Eq.trans ?_ eq
  exact u.strength_change b (fun z => nextTrit (m+i) z.1 + digit i z.2)
    u (Equiv.refl _) (fun _ => rfl) b a (fun _ _ => Iff.rfl)
    (fun x y he => partition i le_rfl x y (ctx x y he))

end StationaryWords.GeometricSource
