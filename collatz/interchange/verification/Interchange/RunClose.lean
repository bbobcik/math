module

public import Interchange.Closing

/-! Extend an original run of ones until a legal exit can close the
prescribed difference cheaply. Write u = b − 1. During this run u is
positive. A visitor zero multiplies u by 3/2 and a visitor one
multiplies u + 3^k by 3/2. Neither can repeat forever. -/
@[expose] public section
namespace Collatz.Interchange

/-- On original zeros each visitor one spends one unit of k.
At fixed k, successive halvings of b cannot continue indefinitely.
The factor (u + 3^k)/2^k controls the cost of the final exit. -/
theorem close_gap (k b : ℕ) (hb : 0 < b) : ∃ w, tailWord w ∧ closes k b w ∧
    2^k*(3*4^w.count true) ≤ 4*3^w.count true*(b-1+3^k) := by
  induction k generalizing b with
  | zero =>
    obtain ⟨w,hw,hc,bd⟩ := close_equal b
    exact ⟨_,hw,hc,by simpa [show b-1+1 = b by omega] using bd.resolve_left hb.ne'⟩
  | succ k ih =>
    induction b using Nat.strong_induction_on with
    | ind b bh =>
      by_cases even : b%2 = 0
      · obtain ⟨w,hw,hc,bd⟩ := bh (b/2) (by omega) (by omega)
        refine ⟨_,tail_zero hw,hc.zz (by omega),?_⟩
        simpa using bd.trans (Nat.mul_le_mul_left _
          (show b/2-1+3^(k+1) ≤ b-1+3^(k+1) by omega))
      have odd : 3^k%2 = 1 := by rw [Nat.pow_mod]; simp
      have ps : 0 < 3^k := by positivity
      obtain ⟨w,hw,hc,bd⟩ := ih ((b+3^k)/2) (by omega)
      refine ⟨_,tail_zero hw,hc.zo (by omega),?_⟩
      simp only [List.count_cons,beq_iff_eq,Bool.false_eq_true,↓reduceIte,Nat.add_zero,
        pow_succ' 2 k,pow_succ 3 k,mul_assoc 2]
      apply (Nat.mul_le_mul_left 2 bd).trans
      rw [mul_left_comm 2 (4*_)]
      exact Nat.mul_le_mul_left _ (by omega)

def stretch (k u h v g : ℕ) :=
  ∀ w, closes h (v+1) w → closes k (u+1) (ones g ++ w)

theorem stretch.refl (k u : ℕ) : stretch k u k u 0 := fun _ e => e

theorem stretch.trans {k u h v i x g t : ℕ} (a : stretch k u h v g)
    (b : stretch h v i x t) : stretch k u i x (g+t) := by
  intro w e
  rw [show ones (g+t) = ones g ++ ones t from List.replicate_add ..,List.append_assoc]
  exact a _ (b _ e)

theorem stretch.odd {k u v : ℕ} (e : 2*v = 3*u+3^k) :
    stretch k u k v 1 := fun _ h => h.oo (by omega)

theorem stretch.even {k u v : ℕ} (e : 2*v = 3*u) :
    stretch k u (k+1) v 1 := fun _ h => h.oz (by omega)

/-- Wait for a visitor one. The auxiliary power of three lets us
induct on a strictly shrinking positive integer instead of u. -/
private theorem before_one (k u : ℕ) (pos : 0 < u) :
    ∃ h v g, stretch k u h v g ∧ 0 < g ∧ 3^h ≤ 2*v ∧
      (v+3^h)*2^g*2^k ≤ (u+3^k)*3^g*2^h := by
  suffices ∀ m r : ℕ, u = 3^r*m →
      ∃ h v g, stretch k u h v g ∧ 0 < g ∧ 3^h ≤ 2*v ∧
        (v+3^h)*2^g*2^k ≤ (u+3^k)*3^g*2^h from this u 0 (by simp)
  intro m
  induction m using Nat.strong_induction_on generalizing k u with
  | ind m ih =>
    intro r eq
    have odd : 3^k%2 = 1 := by rw [Nat.pow_mod]; simp
    by_cases par : u%2 = 0
    · have pm : m%2 = 0 := by rw [eq,Nat.mul_mod,show 3^r%2=1 by rw [Nat.pow_mod]; simp] at par; simpa using par
      have mp : 0 < m := Nat.pos_of_mul_pos_left (eq ▸ pos : 0 < 3^r*m)
      let y := 3*(u/2)
      have ey : 2*y = 3*u := by unfold y; omega
      have ee : y = 3^(r+1)*(m/2) := by
        rw [pow_succ',mul_assoc]
        unfold y
        congr 1
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
        rw [mul_left_comm 2 (3^r),show 2*(m/2) = m by omega,← eq]
        omega
      obtain ⟨h,v,g,s,_,low,bd⟩ := ih (m/2) (by omega) (k+1) y (by omega) (r+1) ee
      refine ⟨h,v,1+g,(stretch.even ey).trans s,by omega,low,?_⟩
      rw [pow_add,pow_add 3]
      rw [pow_succ 2 k,pow_succ 3 k] at bd
      have cmp := Nat.mul_le_mul_right (3^g*2^h) (show y+3^k*3 ≤ 3*(u+3^k) by omega)
      nlinarith only [bd,cmp]
    · let y := (3*u+3^k)/2
      have hy : 2*y = 3*u+3^k := by unfold y; omega
      refine ⟨k,y,1,stretch.odd hy,by decide,by omega,?_⟩
      exact Nat.mul_le_mul_right _ (by rw [pow_one,pow_one]; omega)


/-- After a visitor one, stop at the very next visitor zero.
It saves at least one sixth of the normalized cost. -/
private theorem before_zero (k u : ℕ) (low : 3^k ≤ 2*u) :
    ∃ v g, stretch k u (k+1) v g ∧ 0 < g ∧ 0 < v ∧
      6*(v+3^(k+1))*2^g ≤ 10*(u+3^k)*3^g := by
  suffices ∀ m r : ℕ, u+3^k = 3^r*m →
      ∃ v g, stretch k u (k+1) v g ∧ 0 < g ∧ 0 < v ∧
        6*(v+3^(k+1))*2^g ≤ 10*(u+3^k)*3^g from this (u+3^k) 0 (by simp)
  intro m
  induction m using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    intro r eq
    have odd : 3^k%2 = 1 := by rw [Nat.pow_mod]; simp
    have pos : 0 < 3^k := by positivity
    by_cases par : u%2 = 0
    · have e : 2*(3*(u/2)) = 3*u := by omega
      refine ⟨_,1,stretch.even e,by decide,by omega,?_⟩
      rw [pow_one,pow_one,pow_succ]
      omega
    · have pm : m%2 = 0 := by
        have h : (u+3^k)%2 = 0 := by omega
        rw [eq,Nat.mul_mod,show 3^r%2=1 by rw [Nat.pow_mod]; simp] at h
        simpa using h
      have mp : 0 < m := Nat.pos_of_mul_pos_left (show 0 < 3^r*m by rw [← eq]; omega)
      let y := (3*u+3^k)/2
      have ey : 2*y = 3*u+3^k := by unfold y; omega
      have ee : y+3^k = 3^(r+1)*(m/2) := by
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
        rw [mul_left_comm 2 (3^(r+1)),show 2*(m/2) = m by omega,pow_succ',mul_assoc,← eq]
        omega
      obtain ⟨v,g,s,_,pv,bd⟩ := ih (m/2) (by omega) y (by omega) (r+1) ee
      refine ⟨v,1+g,(stretch.odd ey).trans s,by omega,pv,?_⟩
      rw [pow_add 2 1,pow_add 3 1]
      have id := congrArg (fun z => z*3^g) ey
      nlinarith only [bd,id]

/-- Every passage from one visitor one to the following zero
makes progress. Iterating also makes the original run as long as
desired. No estimate for its duration is required. -/
theorem squeeze (k u N : ℕ) (pos : 0 < u) :
    ∃ h v g, stretch k u h v g ∧ N ≤ g ∧ 0 < v ∧
      (N+5)*(v+3^h)*2^g*2^k ≤ 5*(u+3^k)*3^g*2^h := by
  induction N generalizing k u with
  | zero => exact ⟨k,u,0,stretch.refl k u,le_rfl,pos,le_rfl⟩
  | succ N ih =>
    obtain ⟨i,x,t,s,ht,lo,e⟩ := before_one k u pos
    obtain ⟨y,r,a,_,py,f⟩ := before_zero i x lo
    obtain ⟨h,v,g,b,hg,pv,w⟩ := ih (i+1) y py
    refine ⟨h,v,t+(r+g),s.trans (a.trans b),by omega,pv,?_⟩
    rw [pow_succ 2 i] at w
    have comb : 6*(y+3^(i+1))*2^r*2^t*2^k ≤ 10*(u+3^k)*3^t*2^i*3^r := by
      have l := Nat.mul_le_mul_right (2^t*2^k) f
      have z := Nat.mul_le_mul_right (10*3^r) e
      nlinarith only [l,z]
    have cp : (N+1+5)*5 ≤ (N+5)*6 := by omega
    have A := Nat.mul_le_mul_right (6*(2^r*2^t*2^k)) w
    have B := Nat.mul_le_mul_right (5*3^g*2^h) comb
    have C := Nat.mul_le_mul_right ((v+3^h)*2^g*2^r*2^t*2^k*2^i*2) cp
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 10*2^i by positivity)
    rw [pow_add 2 t,pow_add 2 r,pow_add 3 t,pow_add 3 r]
    nlinarith only [A,B,C]

end Collatz.Interchange
