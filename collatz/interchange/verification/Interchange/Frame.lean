module

public import Interchange.Band

/-! Choose all data preceding the wait. The two lost powers of two
could be charged more precisely. A bound by the whole preparatory
length makes both sides of the height band immediate. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

structure Frame where
  m : ℕ
  P : ℕ
  Q : ℕ
  V : ℕ → Bool

namespace Frame
variable (f : Frame)

def i := f.m+(f.P+f.Q+3)
def C : ℝ := 2^(f.i+9600)
def U : ℝ := 3*f.C
def path (L : ℕ) := ones f.m ++ prepare f.P f.Q ++ recordOf f.V L
/-- The large fixed opening serves two purposes. Its length pays
for signed separation. Its multiplier survives both the preparation
and the worst allowed decrease during the wait. -/
def suited (H : ℝ) :=
  1 < H ∧ 2 ≤ f.P ∧ threshold ≤ f.Q ∧ forces f.P ∧ History f.V ∧
  (∃ h : ℕ, openingBound (f.P+f.Q+3) ≤ h ∧ 3*(threshold+2)+2*h ≤ f.m) ∧
  (H+maxPrice+2)*2^(f.P+f.Q+3)*2^9600 ≤ ((3:ℝ)/2)^f.m

theorem length (L : ℕ) : (f.path L).length = f.i+L := by
  simp only [path,List.length_append,ones_len,prep_length,record_length,i]

theorem exists_frame {H : ℝ} (pos : 1 < H) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ m ≥ m₀, ∃ f : Frame, f.m = m ∧ f.suited H := by
  obtain ⟨P,p,force⟩ := prep_exists
  obtain ⟨V,h⟩ := history_exists
  obtain ⟨a,la⟩ := exists_nat_gt (openingBound (P+threshold+3))
  obtain ⟨b,lb⟩ := pow_unbounded_of_one_lt
    ((H+maxPrice+2)*2^(P+threshold+3)*2^9600) (by norm_num : (1:ℝ) < 3/2)
  refine ⟨max (3*(threshold+2)+2*a) b,by omega,fun m hm =>
    ⟨⟨m,P,threshold,V⟩,rfl,pos,p,le_rfl,force,h,⟨a,la.le,?_⟩,?_⟩⟩
  · exact (le_max_left ..).trans hm
  · exact lb.le.trans (pow_le_pow_right₀ (by norm_num) ((le_max_right ..).trans hm))

theorem cuts {n L : ℕ} (a : realizes n (f.path L)) :
    realizes n (ones f.m) ∧ realizes (height n f.m) (prepare f.P f.Q) ∧
      realizes (height n f.i) (recordOf f.V L) := by
  obtain ⟨u,v⟩ := split_word.mp a
  obtain ⟨d,e⟩ := split_word.mp u
  rw [ones_len] at e
  rw [List.length_append,ones_len,prep_length] at v
  exact ⟨d,e,v⟩

theorem mi : f.m ≤ f.i := Nat.le_add_right ..

theorem one : 1 ≤ f.C := one_le_pow₀ (by norm_num)
theorem pos : 0 < f.C := zero_lt_one.trans_le f.one

variable {H : ℝ} (s : f.suited H)
include s

theorem large (A : ℝ) : ∃ M : ℕ, ∀ L ≥ M, ∀ n, realizes n (f.path L) →
    A*((L:ℝ)+1) < n := by
  obtain ⟨M,high⟩ := s.2.2.2.2.1.after_fixed f.i A
  exact ⟨M,fun L l n a => high L l n a.1 (f.cuts a).2.2⟩

theorem band {n L : ℕ} (a : realizes n (f.path L)) (big : 1 < n) :
    Band n f.m (f.i+L) (H+maxPrice+2) f.C := by
  obtain ⟨init,_,b⟩ := f.cuts a
  obtain ⟨pos,_,_,_,hist,_,h⟩ := s
  have seg := hist.segment b
  have high (r) (l : f.m ≤ r) (u : r ≤ f.i+L) : H+maxPrice+2 ≤ gain n r := by
    rw [← gain_run init le_rfl] at h
    let A := f.P+f.Q+3
    rw [mul_right_comm _ ((2:ℝ)^A)] at h
    have mid (j) (l' : f.m ≤ j) (u' : j ≤ f.i) : (H+maxPrice+2)*2^9600 ≤ gain n j := by
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^A)
      exact h.trans (by rw [mul_comm (gain n j)]; exact crude_ratio l' u')
    rcases le_total r f.i with hr|hr
    · exact (le_mul_of_one_le_right (by linarith [maxPrice_ge])
        (one_le_pow₀ (by norm_num))).trans (mid _ l hr)
    · exact le_of_mul_le_mul_right ((mid _ f.mi le_rfl).trans (seg.gains hr u).1)
        (by positivity)
  have st (r) (l : 0 < r) (u : r ≤ f.i+L) : 1 < gain n r := by
    rcases le_total r f.m with hr|hr
    · rw [gain_run init hr]
      exact one_lt_pow₀ (by norm_num) l.ne'
    · exact lt_of_lt_of_le (by linarith [maxPrice_ge]) (high r hr u)
  have top (r) (u : r ≤ f.i) : gain n r ≤ 2^f.i := by
    have h := crude_upper (n := n) (Nat.zero_le r) (by simpa using u : r ≤ 0+f.i)
    rwa [gain_zero,one_mul] at h
  refine ⟨big,fun r l => ⟨?_,?_⟩,st,high⟩
  · rcases Nat.eq_zero_or_pos r with rfl|e
    · rw [gain_zero]
    · exact (st _ e l).le
  · rw [C,pow_add]
    rcases le_total r f.i with hr|hr
    · exact (top _ hr).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    · exact (seg.gains hr l).2.trans (mul_le_mul_of_nonneg_right (top _ le_rfl) (by positivity))


theorem prepare_path {n L : ℕ} (a : realizes n (f.path L))
    (big : f.C*maxPrice*((↑(f.i+L:ℕ):ℝ)+1) < n) :
    Guard n f.m f.P f.Q L f.C ∧ Route n f.m f.i L f.U := by
  obtain ⟨init,prep,seg⟩ := f.cuts a
  have one := maxPrice_ge
  have c := f.one
  have size := (le_mul_of_one_le_left (by positivity)
    (one_le_mul_of_one_le_of_one_le c one)).trans_lt big
  have bn : 1 < n := by exact_mod_cast (show (1:ℝ) < n by linarith)
  have b := f.band s a bn
  obtain ⟨pos,_,q,force,hist,long,_⟩ := s
  have tall (r) (l : f.m ≤ r) (u : r ≤ f.i+L) :
      (maxPrice+2)*(n:ℝ) ≤ val n r := by
    have hi := (mul_le_mul_of_nonneg_right (b.floor r l u) (Nat.cast_nonneg n)).trans
      (b.estimate u).1
    unfold val
    linarith only [hi,mul_nonneg (zero_lt_one.trans pos).le (Nat.cast_nonneg (α := ℝ) n)]
  refine ⟨⟨init,prep,hist.segment seg,force,q,long,f.pos,tall,?_,big⟩,
    ⟨init,f.mi,?_,hist.segment seg,?_,?_,b.top size le_rfl⟩⟩
  · intro j k _ jk l
    exact (b.whole j (jk.trans l)).2.trans (le_mul_of_one_le_right f.pos.le (b.whole k l).1)
  · have x := weight init
    have y := weight prep
    rw [ones_len,ones_weight] at x
    rw [prep_length,prep_count] at y
    rw [i,odds_add,x,y]
    omega
  · intro r _ l
    exact ⟨(b.whole r l).1,(b.whole r l).2.trans
      (le_mul_of_one_le_left f.pos.le (by norm_num))⟩
  · intro r l u
    exact (mul_le_mul_of_nonneg_right (by linarith : (3:ℝ) ≤ maxPrice+2)
      (Nat.cast_nonneg n)).trans (tall r l u)

theorem eventually_big (A : ℝ) (pos : 0 ≤ A) (d : ℕ) :
    ∃ M : ℕ, ∀ L ≥ M, ∀ n, realizes n (f.path L) →
      A*(↑(f.i+L+d:ℕ)+1) < n := by
  obtain ⟨M,hi⟩ := f.large s (A*((f.i:ℝ)+d+1))
  refine ⟨M,fun L l n a => lt_of_le_of_lt ?_ (hi L l n a)⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ pos
  push_cast
  nlinarith only [show (0:ℝ) ≤ f.i*(L:ℝ) by positivity,
    show (0:ℝ) ≤ d*(L:ℝ) by positivity]

end Frame
end Collatz.Interchange
