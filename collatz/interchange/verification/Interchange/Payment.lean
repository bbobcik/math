module

public import Interchange.Decoder

/-! Payment for a positive change of weight. Shorten the preceding run
of odd inputs by exactly the extra weight of the replacement. Its price
is therefore the same as the original run and suffix together. -/
@[expose] public section
namespace Collatz.Interchange

/-- Deleting the first d odd ticks in the run of length r+d rescales
the new source by 2^d and the new endpoint by 3^d, on adding one. -/
theorem shorter_run {n x r d : ℕ} (a : realizes n (ones (r+d))) (hx : 0 < x)
    (e : 2^d*(x+1) = n+1) :
    realizes x (ones r) ∧ height n (r+d)+1 = 3^d*(height x r+1) := by
  obtain ⟨u,hu⟩ := run_dvd a
  have pos : 0 < u := Nat.pos_of_mul_pos_left (hu ▸ Nat.succ_pos n : 0 < 2^(r+d)*u)
  have he : x+1 = 2^r*u := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^d by positivity)
    rw [e,hu,pow_add]
    ring
  have hy : 3^r*u-1+1 = 3^r*u := Nat.sub_add_cancel (by
    have : 0 < 3^r*u := by positivity
    omega)
  obtain ⟨bits,value⟩ := (run_iff x (3^r*u-1) r).mp (by rw [he,hy]; ring)
  refine ⟨⟨hx,by rw [ones_len,bits]⟩,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^(r+d) by positivity)
  rw [run_eq a,hu,value,hy,pow_add,pow_add]
  ring

/-- This constructs a real visitor to the endpoint for any admitted
positive shift. Its affordability at the original threshold is checked
separately, since n here is the start of the run. -/
theorem pay {n x r d : ℕ} {w : Word} (a : realizes n (ones (r+d) ++ w))
    (hx : 0 < x) (e : 2^d*(x+1) = n+1) (hs : (d : ℤ) ∈ shifts w) :
    height x (r+w.length) = height n (r+d+w.length) ∧
    odds x (r+w.length) = r+d+w.count true ∧ realizes x (ones r) := by
  obtain ⟨hr,hw⟩ := split_word.mp a
  rw [ones_len] at hw
  obtain ⟨xr,he⟩ := shorter_run hr hx e
  obtain ⟨v,hl,hv,hp⟩ := (shifts_iff _ _).mp hs
  have eq : v.count true = w.count true+d := by omega
  obtain ⟨path,val⟩ := match_path hw (height_pos hx r) hl hv (by
    rw [he,eq,pow_add,mul_assoc])
  have ho := weight path
  have hx' := weight xr
  rw [hl] at val ho
  rw [ones_len, ones_weight] at hx'
  rw [height_add,height_add,odds_add,hx',ho,eq]
  exact ⟨val,by omega,xr⟩

/-- A visitor using an odd first tick may instead begin at its first
successor, provided that successor is still below the original start. -/
theorem visit.afterOne {n t x s : ℕ} (h : visit n t x (s+1)) (e : tick x < n) :
    visit n t (tick x) s := by
  obtain ⟨hp,_,he,hb⟩ := h
  rw [Nat.add_comm,odds_add] at hb
  change odds x 1 + odds (tick x) s ≤ _ at hb
  exact ⟨tick_pos hp,e,he,by omega⟩

end Collatz.Interchange
