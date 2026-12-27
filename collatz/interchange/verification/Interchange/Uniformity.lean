module

public import Interchange.Assembly
public import Interchange.Design

/-! The waits used for a prescribed tolerance must serve every pair
of lifts. All size conditions below follow from the same lower
bound at the beginning of the history, before choosing a lift. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

namespace Design
variable {B : Word} (d : Design B) {H : ℝ} (s : d.fits H)

theorem one : 1 ≤ d.C := one_le_mul_of_one_le_of_one_le d.f.one (one_le_pow₀ (by norm_num))

def precise (F L : ℕ) (ε : ℝ) :=
  ∀ n, realizes n (d.f.path L) → 3^F < n ∧
    d.C*(↑(d.f.i+L+(d.q+d.e.cap):ℕ)+1) < ε*n

include s

theorem precision (F : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∃ M : ℕ, ∀ L ≥ M, d.precise F L ε := by
  have pos := zero_le_one.trans d.one
  obtain ⟨a,u⟩ := d.f.large s.1 ((3:ℝ)^F)
  obtain ⟨b,v⟩ := d.f.eventually_big s.1 (d.C/ε) (by positivity) (d.q+d.e.cap)
  refine ⟨a+b, fun L l n w => ⟨?_,?_⟩⟩
  · have large := (le_mul_of_one_le_right (by positivity) (by simp)).trans_lt (u L (by omega) n w)
    exact_mod_cast large
  · have h := v L (by omega) n w
    rwa [div_mul_eq_mul_div,div_lt_iff₀ p,mul_comm (n:ℝ)] at h

theorem reliable_at {L F : ℕ} {ε : ℝ} {w : Word} (r : d.e.allowed w)
    (b : d.funded L) (fine : d.precise F L ε) :
    reliable H d.C ε d.f.m F (d.word L w) := by
  constructor
  · obtain ⟨n,_,h⟩ := many_all (d.word L w) 0
    exact (d.bands s r h (d.size b r h).1).confined h rfl
  intro n a
  obtain ⟨large,hi⟩ := fine n (d.cut a).2.1
  obtain ⟨hn,t,_⟩ := d.size b r a
  have band := d.bands s r a hn
  refine ⟨band.above,band.inBand (by exact_mod_cast t),a,?_,?_⟩
  · intro j l
    rcases Nat.eq_zero_or_pos j with rfl|e
    · exact large
    · exact large.trans (band.above.2 _ e l)
  · intro j l
    apply band.close _ l
    apply lt_of_le_of_lt _ hi
    have le : (d.word L w).length ≤ d.f.i+L+(d.q+d.e.cap) := by
      rw [word_len,← add_assoc]
      exact Nat.add_le_add_left (d.e.short r) _
    exact mul_le_mul_of_nonneg_left (add_le_add_left (by exact_mod_cast le) _)
      (zero_le_one.trans d.one)

theorem parse_head (L : ℕ) : ∃ pre : List Word, d.headWord L = ones d.f.m ++ pre.flatten ∧
    ∀ r ∈ pre, full r := by
  have h := s.1.2.1
  have b := s.2.2.2.2.2.1
  let w := ones (d.f.P-1) ++ crest d.f.Q ++ recordOf d.f.V L
  obtain ⟨pre,e,good⟩ := parse (q := d.q) (by omega) w
  refine ⟨pre,?_,good⟩
  have eq : crest (d.f.P+1) = lead ++ ones (d.f.P-1) := by
    conv => lhs; rw [show d.f.P+1 = 2+(d.f.P-1) by omega,crest,ones_add]
    rfl
  simp only [headWord,Frame.path,prepare,eq,e,w,List.append_assoc]

theorem high {L : ℕ} (h : d.funded L) : H < 3*d.C := by
  obtain ⟨n,_,a⟩ := many_all (d.f.path L) 0
  have big := (h.2.2 n a).2.2
  have bn : 1 < n := by
    have := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans_lt big
    omega
  have band := d.f.band s.1 a bn
  have le := d.f.mi.trans (Nat.le_add_right d.f.i L)
  have bd := (band.floor _ le_rfl le).trans (band.whole _ le).2
  have cap : d.f.C ≤ d.C := le_mul_of_one_le_right d.f.pos.le (one_le_pow₀ (by norm_num))
  linarith only [bd,cap,d.one,maxPrice_ge]

end Design
end Collatz.Interchange
