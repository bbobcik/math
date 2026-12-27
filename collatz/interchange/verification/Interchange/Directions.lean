module

public import Interchange.Lengths

/-! All signs concern the two actual orbits. A word of positive
length cannot have multiplier one. Once its numerator is below
the incoming height the sign is therefore independent of the lift. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

structure Precise (n : ℕ) (w : Word) (D : ℕ) (ε : ℝ) : Prop where
  bits : realizes n w
  high : ∀ i ≤ w.length, 3^D < height n i
  close : ∀ i ≤ w.length, gain n i ≤ (height n i:ℝ)/n ∧
    (height n i:ℝ)/n < gain n i+ε

theorem signs {x : ℕ} {w : Word} (r : realizes x w) (a : 3^w.length < x) :
    (2^w.length < 3^w.count true → x < height x w.length) ∧
    (3^w.count true < 2^w.length → height x w.length < x) := by
  have numlt : num w < x := by
    refine lt_of_le_of_lt ((ordinary_bound w).trans ?_) a
    rw [← bit_counts,add_comm,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  constructor
  · intro l
    apply Nat.lt_of_mul_lt_mul_left (a := 2^w.length)
    rw [affine r]
    exact (Nat.mul_lt_mul_of_pos_right l r.1).trans_le (Nat.le_add_right ..)
  · intro l
    apply Nat.lt_of_mul_lt_mul_left (a := 2^w.length)
    rw [affine r]
    have b := Nat.mul_le_mul_right x l
    rw [Nat.succ_mul] at b
    exact (Nat.add_lt_add_left numlt _).trans_le b

namespace Precise
variable {n n' D : ℕ} {w w' : Word} {ε : ℝ} (a : Precise n w D ε)
include a

theorem direction {u v z : Word} (eq : w = u ++ v ++ z) (le : v.length ≤ D) :
    (2^v.length < 3^v.count true → higher n u.length (u++v).length) ∧
    (3^v.count true < 2^v.length → lower n u.length (u++v).length) := by
  subst w
  have l := a.high u.length (by simp)
  have f := signs (split_word.mp (split_word.mp a.bits).1).2
    ((Nat.pow_le_pow_right (by decide) le).trans_lt l)
  simpa only [higher,lower,List.length_append,height_add] using f

theorem near {u v u' v' : Word} (b : Precise n' w' D ε)
    (e : w = u ++ v) (f : w' = u' ++ v')
    (length : u.length = u'.length) (weight : u.count true = u'.count true) :
    closeAt n n' u.length ε := by
  subst w w'
  have eq := gain_word (split_word.mp a.bits).1
  have eq' := gain_word (split_word.mp b.bits).1
  rw [slope,length,weight,← slope,← eq',← length] at eq
  have c := a.close u.length (by simp)
  have c' := b.close u.length (by rw [length]; simp)
  unfold closeAt
  rw [abs_lt]
  constructor <;> linarith

end Precise

/-- At the final cut the two prefixes have equal lengths and weights.
At every earlier entrance they are identical. The last fall is
supplied separately, since the two last words differ. -/
theorem compare_marks {n n' m D : ℕ} {u v c : Word} {rs : List Word} {ε : ℝ}
    (a : Precise n (c++u) D ε) (b : Precise n' (c++v) D ε)
    (e : c = ones m ++ rs.flatten)
    (ret : ∀ r ∈ rs, full r ∧ r.length ≤ D)
    (len : u.length = v.length) (wt : u.count true = v.count true)
    (fall : lower n c.length (c++u).length) (fall' : lower n' c.length (c++u).length) :
    marks n n' m (rs++[u]) ε := by
  subst c
  let front := fun j => ones m ++ (rs.take j).flatten
  have split (j) : ones m ++ rs.flatten = front j ++ (rs.drop j).flatten := by
    rw [show front j = _ from rfl, List.append_assoc,← List.flatten_append,List.take_append_drop]
  have endlen : (rs++[u]).length = rs.length+1 := by simp
  constructor
  · intro j le
    by_cases cut : j ≤ rs.length
    · rw [List.take_append_of_le_length cut]
      have h := a.near (u := front j) (u' := front j)
        (v := (rs.drop j).flatten ++ u) (v' := (rs.drop j).flatten ++ v) b
        (by rw [split j,List.append_assoc]) (by rw [split j,List.append_assoc]) rfl rfl
      simpa only [front,List.length_append,ones_len] using h
    · rw [List.take_of_length_le (by omega),List.flatten_append,List.flatten_singleton]
      have h := a.near (u := ones m ++ rs.flatten ++ u) (u' := ones m ++ rs.flatten ++ v)
        (v := []) (v' := []) b (by simp) (by simp)
        (by simp [len]) (by simp [wt])
      simpa only [List.length_append,ones_len,add_assoc] using h
  · intro j lt
    dsimp only
    by_cases cut : j < rs.length
    · rw [List.take_append_of_le_length cut.le,List.take_append_of_le_length cut,
        List.take_succ_eq_append_getElem cut,List.flatten_append,List.flatten_singleton]
      obtain ⟨fullr,l⟩ := ret _ (List.getElem_mem cut)
      have join : ones m ++ rs.flatten = front j ++ rs[j] ++ (rs.drop (j+1)).flatten := by
        rw [split (j+1)]
        simp only [front,List.take_succ_eq_append_getElem cut,List.flatten_append,
          List.flatten_singleton,List.append_assoc]
      have da := a.direction (u := front j) (z := (rs.drop (j+1)).flatten ++ u)
        (by rw [join,List.append_assoc]) l
      have db := b.direction (u := front j) (z := (rs.drop (j+1)).flatten ++ v)
        (by rw [join,List.append_assoc]) l
      have ne : 2^rs[j].length ≠ 3^rs[j].count true := by
        have even := (show Even (2:ℕ) by decide).pow_of_ne_zero fullr.positive.ne'
        intro eq
        rw [eq] at even
        exact (Nat.not_even_iff_odd.mpr ((show Odd (3:ℕ) by decide).pow)) even
      simp only [front,List.length_append,ones_len,add_assoc] at da db ⊢
      rcases lt_or_gt_of_ne ne with x|x
      · exact Or.inl ⟨da.1 x,db.1 x⟩
      · exact Or.inr ⟨da.2 x,db.2 x⟩
    · have eq : j = rs.length := by omega
      subst j
      rw [List.take_append_of_le_length le_rfl,List.take_length,← endlen,List.take_length,
        List.flatten_append,List.flatten_singleton]
      exact Or.inr (by simpa only [List.length_append,ones_len,add_assoc] using And.intro fall fall')

end Collatz.Interchange
