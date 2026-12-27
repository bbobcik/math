module

public import Interchange.Affine

/-! All replacements of a suffix at a matching cut. The search ranges
over weights, not over the exponentially many words of that length.
The implementation takes the earliest parity from the numerator. -/
@[expose] public section
namespace Collatz.Interchange

/-- At odd numerator there must be a remaining odd tick. The guard
prevents an impossible subtraction from silently truncating to zero. -/
def reads : ℕ → ℕ → ℕ → Bool
  | 0, p, a => p == 0 && a == 0
  | l+1, p, a =>
    if a % 2 == 0 then reads l p (a/2)
    else match p with
    | 0 => false
    | b+1 => 3^b ≤ a && reads l b ((a-3^b)/2)

theorem reads_num (w : Word) : reads w.length (w.count true) (num w) = true := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simp [num,reads,ih]
    · have h : (2*num w + 3^w.count true)%2 = 1 := by
        have : (3^w.count true)%2 = 1 := by rw [Nat.pow_mod]; simp
        omega
      simp [num,reads,h,ih]

theorem reads_iff (l p a : ℕ) : reads l p a = true ↔
    ∃ w : Word, w.length = l ∧ w.count true = p ∧ num w = a := by
  refine ⟨?_,by rintro ⟨w,rfl,rfl,rfl⟩; exact reads_num w⟩
  induction l generalizing p a with
  | zero =>
    simp only [reads, Bool.and_eq_true, beq_iff_eq]
    rintro ⟨rfl,rfl⟩
    exact ⟨[],rfl,rfl,rfl⟩
  | succ l ih =>
    rw [reads.eq_def]
    dsimp only
    split
    · rename_i h
      intro e
      obtain ⟨w,hl,hp,ha⟩ := ih p _ e
      refine ⟨false::w, by simp [hl], by simp [hp], ?_⟩
      simp only [beq_iff_eq] at h
      simp [num,ha]
      omega
    · cases p with
      | zero => simp
      | succ p =>
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rintro ⟨h,e⟩
        obtain ⟨w,hl,hp,ha⟩ := ih p _ e
        refine ⟨true::w, by simp [hl], by simp [hp], ?_⟩
        have ho : (3^p)%2 = 1 := by rw [Nat.pow_mod]; simp
        simp only [beq_iff_eq] at *
        simp [num,ha,hp]
        omega

/-- Equal shifted numerators imply the same endpoint provided the
linear terms agree. The length and the weight are counted separately. -/
def accepts (w : Word) (p : ℕ) : Bool :=
  num w + 3^p ≥ 3^w.count true &&
  reads w.length p (num w + 3^p - 3^w.count true)

theorem accepts_iff (w : Word) (p : ℕ) : accepts w p = true ↔
    ∃ v : Word, v.length = w.length ∧ v.count true = p ∧ shifted v = shifted w := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, reads_iff]
  have hw := shift_identity w
  constructor
  · rintro ⟨h,v,hl,hp,hn⟩
    refine ⟨v,hl,hp,?_⟩
    have := shift_identity v
    rw [hl,hp] at this
    omega
  · rintro ⟨v,hl,hp,h⟩
    have := shift_identity v
    rw [hl,hp,h] at this
    exact ⟨by omega,v,hl,hp,by omega⟩

/-- All signed excesses in chronological suffix replacements. The
range includes both the empty set of odd inputs and a full run. -/
def shifts (w : Word) : List ℤ :=
  ((List.range (w.length+1)).filter (accepts w)).map fun (p : ℕ) => (p : ℤ) - w.count true

theorem shifts_iff (w : Word) (d : ℤ) : d ∈ shifts w ↔
    ∃ v : Word, v.length = w.length ∧ shifted v = shifted w ∧
      (v.count true : ℤ) - w.count true = d := by
  simp only [shifts,List.mem_map,List.mem_filter,List.mem_range,accepts_iff]
  constructor
  · rintro ⟨p,⟨_,v,hl,rfl,h⟩,hd⟩
    exact ⟨v,hl,h,hd⟩
  · rintro ⟨v,hl,h,hd⟩
    have he := List.count_le_length (a := true) (l := v)
    exact ⟨v.count true,⟨by omega,v,hl,rfl,h⟩,hd⟩

/-- Once a real meeting and the linear-term match are given, the
replacement word must have exactly the prescribed shifted numerator. -/
theorem match_num {w v : Word} {n x : ℕ} (a : realizes n w) (b : realizes x v)
    (len : v.length = w.length) (e : height n w.length = height x v.length)
    (m : 3^w.count true*(n+1) = 3^v.count true*(x+1)) :
    shifted v = shifted w := by
  have hn := shifted_affine a
  have hx := shifted_affine b
  rw [e,m,← len] at hn
  exact Nat.add_left_cancel (hx.symm.trans hn)

/-- Conversely, replacing the suffix produces actual input parities
and the desired endpoint. There is no inverse-tree pruning here. -/
theorem match_path {w v : Word} {n x : ℕ} (a : realizes n w) (hx : 0 < x)
    (len : v.length = w.length) (h : shifted v = shifted w)
    (m : 3^w.count true*(n+1) = 3^v.count true*(x+1)) :
    realizes x v ∧ height x v.length = height n w.length := by
  have eq := shifted_affine a
  rw [m,← h] at eq
  have path := (shifted_iff v x (height n w.length)).mp (by rw [len]; exact eq)
  exact ⟨⟨hx,path.1⟩,path.2⟩

end Collatz.Interchange
