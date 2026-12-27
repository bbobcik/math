module

public import Interchange.Frame

/-! Fix the positive shift and the two time estimates before the
new run. Only then choose the precision for transferring contact
and the minimum wait. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

structure Design (B : Word) where
  f : Frame
  E : ℕ
  e : Exit B E
  J : ℕ
  R : ℕ
  q : ℕ

namespace Design
variable {B : Word} (d : Design B)

/-- J bounds the part of the last climb in the wait. R excludes
an opening match. The fixed run q must dominate J and the entire
ending, including its initial rise and the prescribed returns. -/
def fits (H : ℝ) :=
  d.f.suited H ∧ d.f.U ≤ 2^d.E ∧
  window (rate d.f.U d.e.cap) d.J ∧ window (matchRate d.f.U d.f.i d.e.cap) d.R ∧
  d.e.d < d.q ∧ 4 ≤ d.q ∧ 2*(d.J+d.e.cap+d.e.cap)+3*d.e.cap ≤ d.q

theorem choose {f : Frame} {H : ℝ} (s : f.suited H) (B : Word) :
    ∃ d : Design B, d.f = f ∧ d.fits H := by
  obtain ⟨E,hi⟩ := pow_unbounded_of_one_lt f.U (by norm_num : (1:ℝ) < 2)
  obtain ⟨e⟩ := exists_exit B E
  obtain ⟨J,t⟩ := late_scale (rate f.U e.cap)
  obtain ⟨R,u⟩ := late_scale (matchRate f.U f.i e.cap)
  let q := e.d+4+2*(J+e.cap+e.cap)+3*e.cap
  exact ⟨⟨f,E,e,J,R,q⟩,rfl,s,hi.le,t,u,show e.d < q by unfold q; omega,
    show 4 ≤ q by unfold q; omega,show 2*(J+e.cap+e.cap)+3*e.cap ≤ q by unfold q; omega⟩

def S := d.J+d.q+d.e.cap
def D := d.e.precision d.f.i d.q d.J
def C := d.f.C*2^(d.q+d.e.cap)
def headWord (L : ℕ) := d.f.path L ++ ones d.q
def word (L : ℕ) (w : Word) := d.e.stem (d.f.path L) d.q ++ w

theorem word_len (L : ℕ) (w : Word) :
    (d.word L w).length = d.f.i+L+d.q+(base B d.e.g ++ w).length := by
  rw [word,d.e.length,d.f.length]

theorem cut {n L : ℕ} {w : Word} (a : realizes n (d.word L w)) :
    realizes n (d.headWord L) ∧ realizes n (d.f.path L) ∧
    realizes (height n (d.f.i+L)) (ones d.q ++ (base B d.e.g ++ w)) := by
  have b := (split_word.mp (split_word.mp a).1).1
  refine ⟨b,(split_word.mp b).1,?_⟩
  rw [← d.f.length]
  have all : realizes n (d.f.path L ++ (ones d.q ++ (base B d.e.g ++ w))) := by
    simpa only [word,Exit.stem,List.append_assoc] using a
  exact (split_word.mp all).2

/-- The final product dominates both endpoint tests for transfer and
the affine offset for any candidate within the two count bounds. -/
def funded (L : ℕ) :=
  d.J ≤ L ∧ d.R ≤ L ∧ ∀ n, realizes n (d.f.path L) →
    d.f.C*maxPrice*(↑(d.f.i+L:ℕ)+1) < n ∧
    rate d.f.U d.e.cap*((L:ℝ)+1) < n ∧
    (d.D*2^d.S+3^d.S+1)*(d.f.i+L+(d.q+d.e.cap)+1) < n

variable {H : ℝ} (s : d.fits H)
include s

theorem funding : ∃ M : ℕ, ∀ L ≥ M, d.funded L := by
  have pos := d.f.pos
  have pm := zero_le_one.trans maxPrice_ge
  obtain ⟨a,h⟩ := d.f.eventually_big s.1 (d.f.C*maxPrice) (by positivity) 0
  obtain ⟨b,j⟩ := d.f.large s.1 (rate d.f.U d.e.cap)
  obtain ⟨c,k⟩ := d.f.eventually_big s.1 (↑(d.D*2^d.S+3^d.S+1:ℕ)) (by positivity)
    (d.q+d.e.cap)
  refine ⟨a+b+c+d.J+d.R,fun L l => ⟨by omega,by omega,fun n r => ?_⟩⟩
  exact ⟨h L (by omega) n r,j L (by omega) n r,by exact_mod_cast k L (by omega) n r⟩


theorem bands {L n : ℕ} {w : Word} (r : d.e.allowed w)
    (a : realizes n (d.word L w)) (big : 1 < n) :
    Band n d.f.m (d.word L w).length H d.C := by
  obtain ⟨_,b,c⟩ := d.cut a
  have cap := d.e.short r
  have lt := s.1.1
  have len := s.2.2.2.2.2.2
  have band := (d.f.band s.1 b big).weaken (show H ≤ H+maxPrice+2 by linarith [maxPrice_ge]) le_rfl
  rw [d.word_len]
  exact (band.suffix (d.f.mi.trans (Nat.le_add_right ..)) lt (split_word.mp c).1
    (by omega)).weaken le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
      (Nat.add_le_add_left cap d.q)) d.f.pos.le)

theorem guard {n L : ℕ} (a : realizes n (d.headWord L)) (b : d.funded L) :
    protectedCut n (d.f.i+L+d.q) ∧ Route n d.f.m d.f.i L d.f.U := by
  obtain ⟨x,y⟩ := split_word.mp a
  rw [d.f.length] at y
  obtain ⟨g,t⟩ := d.f.prepare_path s.1 x (b.2.2 n x).1
  exact ⟨g.protect y,t⟩

omit s in
theorem size {L n : ℕ} {w : Word} (b : d.funded L) (r : d.e.allowed w)
    (a : realizes n (d.word L w)) :
    1 < n ∧ (d.word L w).length+1 < n ∧ d.D*2^d.S < n ∧ 3^d.S < n ∧
    d.D*((d.word L w).length+1) < n := by
  have large := (b.2.2 n (d.cut a).2.1).2.2
  have cap := d.e.short r
  have le : (d.word L w).length+1 ≤ d.f.i+L+(d.q+d.e.cap)+1 := by rw [word_len]; omega
  have h := (Nat.mul_le_mul_left _ le).trans_lt large
  have lo : d.D ≤ d.D*2^d.S := Nat.le_mul_of_pos_right _ (by positivity)
  have f : d.D*2^d.S+3^d.S+1 < n := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans_lt h
  have j := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans_lt h
  have nn := Nat.zero_le (3^d.S)
  exact ⟨by omega,j,by omega,by omega,(Nat.mul_le_mul_right _ (by omega :
    d.D ≤ d.D*2^d.S+3^d.S+1)).trans_lt h⟩


/-- Supply every hypothesis used in the choice of a shortest success,
including those for a cut in the middle of a piece. -/
theorem estimates {L : ℕ} (b : d.funded L) :
    d.e.Estimates (d.f.path L) d.q d.J d.D := by
  constructor
  · intro n a
    have r := (d.guard s a b).2
    rw [d.f.length]
    have low := r.tall _ (d.f.mi.trans (Nat.le_add_right ..)) le_rfl
    have high := r.top.trans (mul_le_mul_of_nonneg_right s.2.1 (by positivity))
    have pos : (1:ℝ) ≤ n := by exact_mod_cast a.1
    unfold val at high low
    exact ⟨by exact_mod_cast (show (n:ℝ) ≤ height n (d.f.i+L) by linarith),
      by exact_mod_cast high⟩
  · intro n a
    rw [d.f.length]
    exact (d.guard s a b).1
  · intro w r n a
    change realizes n (d.word L w) at a
    obtain ⟨pos,_,big,large,offset⟩ := d.size b r a
    have band := d.bands s r a pos
    obtain ⟨h,orig,suffix⟩ := d.cut a
    obtain ⟨safe,t⟩ := d.guard s h b
    refine ⟨band.above.observes,?_,big,?_,?_⟩
    · change recent n (d.word L w).length _
      rw [word_len]
      exact t.recent s.2.2.1 (b.2.2 n orig).2.1 b.1 safe suffix (d.e.short r)
    · apply large.le.trans
      by_cases end0 : (d.word L w).length = 0
      · change n ≤ height n (d.word L w).length
        rw [end0]; exact le_rfl
      · exact (band.above.2 _ (Nat.pos_of_ne_zero end0) le_rfl).le
    · apply lt_of_le_of_lt (Nat.mul_le_mul_left d.D (band.offset a rfl))
      rw [mul_left_comm]
      exact Nat.mul_lt_mul_of_pos_left offset (by positivity)

theorem visitor {L n : ℕ} {w : Word} (b : d.funded L)
    (r : d.e.allowed w) (a : realizes n (d.word L w)) :
    matchAndMiss n (d.word L w).length d.f.m (d.headWord L).length ∧
    recent n (d.word L w).length d.S := by
  obtain ⟨h,_,suffix⟩ := d.cut a
  obtain ⟨safe,t⟩ := d.guard s h b
  have est := d.estimates s b
  refine ⟨fun x l v => ⟨?_,?_⟩,(est.visible w r n a).2.1⟩
  · rw [word_len] at v ⊢
    exact t.miss s.2.2.2.1 b.2.1 safe suffix (d.e.short r) v
  · rw [headWord,List.length_append,ones_len]
    exact (d.e.necessary est s.2.2.2.2.2.2 r a v).1

end Design
end Collatz.Interchange
