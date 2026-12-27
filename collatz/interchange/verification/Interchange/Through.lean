module

public import Interchange.RunClose

/-! Any fixed word can be placed between the first rise and the
last return. Its zeros spend the initial margin one factor of two
at a time. At each step we retain a continuation for every possible
successful closing word. -/
@[expose] public section
namespace Collatz.Interchange

theorem through (w : Word) (k b : ℕ) (large : 2^w.count false < b)
    (room : w.count false ≤ k) :
    ∃ h v, 1 < v ∧ ∀ t, closes h v t → closes k b (w ++ t) := by
  induction w generalizing k b with
  | nil => exact ⟨k,b,large,fun _ e => e⟩
  | cons a w ih =>
    cases a
    · simp [pow_succ] at large room
      cases k with
      | zero => omega
      | succ k =>
        by_cases even : b%2 = 0
        · obtain ⟨h,v,lv,s⟩ := ih (k+1) (b/2) (by omega) (by omega)
          exact ⟨_,_,lv,fun t e => (s t e).zz (by omega)⟩
        · have odd : 3^k%2 = 1 := by rw [Nat.pow_mod]; simp
          have pp : 0 < 3^k := by positivity
          obtain ⟨h,v,lv,s⟩ := ih k ((b+3^k)/2) (by omega) (by omega)
          exact ⟨_,_,lv,fun t e => (s t e).zo (by omega)⟩
    · simp at large room
      by_cases even : b%2 = 0
      · have odd : 3^k%2 = 1 := by rw [Nat.pow_mod]; simp
        have pp : 0 < 3^k := by positivity
        obtain ⟨h,v,lv,s⟩ := ih k ((3*b+3^k-1)/2) (by omega) room
        exact ⟨_,_,lv,fun t e => (s t e).oo (by omega)⟩
      · obtain ⟨h,v,lv,s⟩ := ih (k+1) ((3*b-1)/2) (by omega) (by omega)
        exact ⟨_,_,lv,fun t e => (s t e).oz (by omega)⟩

/-- After 011 on both sides, an even shift d gives b = (3^d−1)/8. -/
theorem enter {d b : ℕ} {w : Word} (eq : 3^d = 8*b+1) (c : closes d b w) :
    (d : ℤ) ∈ shifts (lead ++ w) := by
  obtain ⟨v,l,p,e⟩ := c
  apply (shifts_iff _ _).mpr
  refine ⟨lead ++ v,by simp [l],?_,by simp [p]⟩
  rw [shifted_append,shifted_append,p,pow_add,eq,show shifted lead = 9 by rfl,
    show lead.length = 3 by rfl]
  have hw := shift_identity w
  have hv := shift_identity v
  rw [p,pow_add,eq,l] at hv
  nlinarith only [hw,hv,e]

private theorem initial (m : ℕ) :
    ∃ b, 3^(2*m) = 8*b+1 ∧ 2^m ≤ b+1 := by
  induction m with
  | zero => exact ⟨0,rfl,le_rfl⟩
  | succ m ih =>
    obtain ⟨b,e,h⟩ := ih
    refine ⟨9*b+1,?_,?_⟩
    · rw [Nat.mul_succ,pow_add,e]; omega
    · rw [pow_succ]; omega

/-- The rise begins with 011. For any requested minimum shift the
ones at the start of the final return can be chosen long enough
to pay for all the ones in the exit, in the indicated ratio. -/
theorem positive_exit (B : Word) (a D : ℕ) (ha : 2 ≤ a) :
    ∃ d g w, D ≤ d ∧ 0 < d ∧ 4 ≤ g ∧ tailWord w ∧
      3*4^w.count true*2^(B.length+1+g) ≤ 4*3^w.count true*3^g ∧
      (d : ℤ) ∈ shifts (crest a ++ B ++ crest g ++ w) := by
  let pre := ones (a-2) ++ B ++ [false]
  let m := pre.count false + D + 2
  obtain ⟨b,eq,hb⟩ := initial m
  have big : 2^pre.count false < b := by
    have e := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show pre.count false+2 ≤ m by unfold m; omega)
    rw [pow_add] at e
    have : 0 < 2^pre.count false := by positivity
    omega
  obtain ⟨k,b',pos,s⟩ := through pre (2*m) b big (by unfold m; omega)
  let u := b'-1
  let N := 5*(u+3^k)*2^(B.length+1)+4
  obtain ⟨h,v,g,st,len,pv,bd⟩ := squeeze k u N (by unfold u; omega)
  obtain ⟨w,hw,hc,price⟩ := close_gap h (v+1) (by omega)
  refine ⟨2*m,g,w,by unfold m; omega,by unfold m; omega,by unfold N at len; omega,hw,?_,?_⟩
  · rw [Nat.add_sub_cancel] at price
    have cheap : 2^(B.length+1)*(v+3^h)*2^g ≤ 3^g*2^h := by
      have low : 5*(u+3^k)*2^(B.length+1) ≤ (N+5)*2^k :=
        le_trans (by unfold N; omega : _ ≤ N+5) (Nat.le_mul_of_pos_right _ (by positivity))
      have l := Nat.mul_le_mul_right ((v+3^h)*2^g) low
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 5*(u+3^k) by positivity)
      nlinarith only [l,bd]
    rw [pow_add 2 (B.length+1)]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^h by positivity)
    have l := Nat.mul_le_mul_right (2^(B.length+1)*2^g) price
    have z := Nat.mul_le_mul_left (4*3^w.count true) cheap
    nlinarith only [l,z]
  · have c := st _ hc
    rw [show u+1 = b' by unfold u; omega] at c
    have shift := enter eq (s _ c)
    have start : crest a = lead ++ ones (a-2) := by
      have t : ones a = ones 2 ++ ones (a-2) := by
        unfold ones
        rw [← List.replicate_add,show 2+(a-2) = a by omega]
      rw [crest,t]
      rfl
    rw [start]
    simpa only [pre,crest,show zeros 1 = [false] by rfl,List.append_assoc] using shift

end Collatz.Interchange
