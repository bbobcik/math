module

public import Interchange.RunBounds
public import Interchange.Decoder

/-! A visitor from below the start of the run cannot appear strictly
inside the final suffix. Once both clocks are present, comparison with
the same multiple of the reference value forces a match. -/
@[expose] public section
namespace Collatz.Interchange

theorem present {n x q s : ℕ} {w : Word} (r : realizes n (ones q ++ w))
    (h : 3*w.count false ≤ q) (small : x < n)
    (meet : height x s = height n (q+w.length)) : w.length ≤ s := by
  obtain ⟨a,b⟩ := split_word.mp r
  rw [ones_len] at b
  have eq := shifted_affine b
  rw [height_add] at meet
  rw [← meet] at eq
  have low : 3^w.count true*(height n q+1) ≤ 2^w.length*(height x s+1) := by omega
  by_contra! hshort
  have hi := low.trans (allowance ((odds_le x s).trans hshort.le))
  rw [← bit_counts w,pow_add, mul_assoc (3^w.count true)] at hi
  have cut := Nat.le_of_mul_le_mul_left hi (by positivity)
  have impossible : 3^q*(n+1) ≤ 3^q*(x+1) := by
    calc
      _ = 2^q*(height n q+1) := (run_eq a).symm
      _ ≤ 2^q*(3^w.count false*(x+1)) := Nat.mul_le_mul_left _ cut
      _ ≤ _ := by
        rw [← mul_assoc, mul_comm (2^q)]
        exact Nat.mul_le_mul_right _ (cube_bound h)
  exact (Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ small) (by positivity)).not_ge impossible

private theorem squeeze {v w : Word} {z y u q m : ℕ}
    (a : realizes z w) (b : realizes y v) (len : v.length = w.length)
    (meet : height y v.length = height z w.length)
    (hz : z+1 = 3^q*u) (ex : v.count true + m = w.count true + q) :
    3^v.count true*(y+1) ≤ 3^v.count true*(3^m*u)+shifted w ∧
    3^m*u ≤ y+2^v.count false := by
  have eq : 3^v.count true*(y+1)+shifted v =
      3^v.count true*(3^m*u)+shifted w := by
    rw [← shifted_affine b,meet,len,shifted_affine a,hz,
      ← mul_assoc,← pow_add,← ex,pow_add,mul_assoc]
  refine ⟨by omega,?_⟩
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 3^v.count true by positivity)
  rw [mul_add,mul_one] at eq
  rw [mul_add]
  have := offset_bound v
  omega

/-- Only h odd departures beyond the nominal run and suffix are
allowed. J controls the largest value after removing them. No restriction
on elapsed visitor time is imposed. The witness l is an actual cut. -/
theorem matching {n x s q h j : ℕ} {w : Word}
    (a : realizes n (ones q ++ w)) (hx : 0 < x) (small : x < n)
    (cap : 3^h*(x+1) ≤ 2^h*(2^j*(n+1))) (long : 2*j + 3*w.count false ≤ q)
    (meet : height x s = height n (q+w.length)) (cost : odds x s ≤ h+q+w.count true) :
    ∃ l v, s = l+w.length ∧ realizes (height x l) v ∧ v.length = w.length ∧
      3^w.count true*(height n q+1) = 3^v.count true*(height x l+1) ∧
      shifted v = shifted w := by
  have hs := present a (by omega) small meet
  obtain ⟨hr,hw⟩ := split_word.mp a
  rw [ones_len] at hw
  obtain ⟨u,hu⟩ := run_dvd hr
  have hz : height n q+1 = 3^q*u := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^q by positivity)
    rw [run_eq hr,hu,mul_left_comm]
  let l := s-w.length
  have hl : s = l+w.length := by omega
  let v := InverseTree.forwardBits w.length (height x l)
  have len : v.length = w.length := InverseTree.forwardBits_length _ _
  have hv : realizes (height x l) v := ⟨height_pos hx l,by rw [len]⟩
  have e : height (height x l) v.length = height (height n q) w.length := by
    rw [len,← height_add,← hl,meet,height_add]
  have c := weight hv
  rw [len] at c
  rw [hl,odds_add,c] at cost
  let m := w.count true + q - v.count true
  have countV := bit_counts v
  have countW := bit_counts w
  have ex : v.count true + m = w.count true + q := by omega
  have bal : m + w.count false = q + v.count false := by omega
  obtain ⟨upper,lower⟩ := squeeze hw hv len e hz ex
  have price : 2^(q+j)*u*shifted w ≤ 3^v.count true*(3^m*u) := by
    calc
      _ ≤ 2^(q+j)*u*(3^w.count true*2^w.count false) :=
        Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans (offset_bound w))
      _ = 3^w.count true*(2^(q+j)*2^w.count false)*u := by ring
      _ ≤ 3^w.count true*3^q*u :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (power_bound long))
      _ = _ := by rw [← pow_add,← ex,pow_add,mul_assoc]
  rw [hu,mul_left_comm (2^j),← mul_assoc (2^q),← pow_add] at cap
  have val := trimmed_match hx (by positivity) (show odds x l ≤ h+m by omega)
    cap long bal upper lower price
  have agree : 3^w.count true*(height n q+1) = 3^v.count true*(height x l+1) := by
    rw [val,hz,← mul_assoc,← mul_assoc,← pow_add,← pow_add,ex]
  exact ⟨l,v,hl,hv,len,agree,match_num hw hv len e.symm agree⟩

end Collatz.Interchange
