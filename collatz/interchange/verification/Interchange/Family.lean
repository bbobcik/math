module

public import Interchange.Uniformity

/-! The word, constants and unbounded set of waits are chosen
before the tolerance. The only varying prefix is the initial
segment of one infinite binary sequence. -/
@[expose] public section
noncomputable section
namespace Collatz.Interchange

namespace Design
variable {B : List Word} (d : Design B.flatten) {H : ℝ} (s : d.fits H)

def family (u v : Word) (F : ℕ) (W : Set ℕ) : Family :=
  ⟨d.f.P,d.f.Q,d.f.V,d.q,rise B.flatten,d.e.g,u,v,3*d.C,F,W⟩

theorem head_eq (u v : Word) (F : ℕ) (W : Set ℕ) (L : ℕ) :
    (d.family u v F W).headWord d.f.m L = d.headWord L := by
  have eq : crest (d.f.P+1) = [false,true] ++ ones d.f.P := by
    rw [crest,ones,List.replicate_succ]
    rfl
  simp only [family,Family.headWord,headWord,Frame.path,prepare,eq,recordOf,List.append_assoc]

include s

theorem legal {u v : Word} {F : ℕ} {W : Set ℕ}
    (a : d.e.allowed u) (b : d.e.allowed v) (e : edit u v) : endings (d.family u v F W) := by
  have h := s.1.2.2.1
  have l := Pair.threshold_pos
  exact ⟨s.1.2.1,l.trans_le h,s.2.2.2.2.2.1,
    show 4 ≤ rise B.flatten by unfold rise; omega,d.e.long,a.1,b.1,e⟩

theorem meets {u v : Word} {K F L : ℕ} {W : Set ℕ} {ε : ℝ}
    (bc : ∀ r ∈ B, full r) (cap : d.C < baseRate^K) (le : 5*K ≤ F) (dur : d.S ≤ F)
    (a : d.e.allowed u) (b : d.e.allowed v) (e : edit u v)
    (loss : 3^(crest d.e.g ++ u).count true < 2^(crest d.e.g ++ u).length)
    (money : d.funded L) (fine : d.precise F L ε)
    (sel : d.e.selected (d.f.path L) d.q u v) :
    goodAt H B d.f.m (d.family u v F W) L ε := by
  have yes (n) (h : realizes n (d.word L u)) :
      firstAt n (d.word L u).length ∧
      matchAndMiss n (d.word L u).length d.f.m (d.headWord L).length ∧
      recent n (d.word L u).length F :=
    ⟨sel.1 n h,(d.visitor s money a h).1,(d.visitor s money a h).2.more dur⟩
  have no (n) (h : realizes n (d.word L v)) := sel.2 n h
  have proof := assemble (m := d.f.m) (L := L) (H := H) (ε := ε)
    (f := d.family u v F W) (d.legal s a b e) bc cap le rfl
  dsimp only at proof
  rw [d.head_eq] at proof
  apply proof (d.parse_head s L) loss
  · simpa only [word,Exit.stem,base,family,headWord,List.append_assoc] using
      d.reliable_at s a money fine
  · simpa only [word,Exit.stem,base,family,headWord,List.append_assoc] using
      d.reliable_at s b money fine
  · simpa only [word,Exit.stem,base,family,headWord,List.append_assoc] using yes
  · simpa only [word,Exit.stem,base,family,headWord,List.append_assoc] using no

end Design

/-- For every sufficiently long opening there is a fixed pair of
endings that decides first contact after unboundedly many waits.
All assertions hold simultaneously for every two positive lifts. -/
theorem firstContactInterchange : interchange := by
  intro H pos B bc
  obtain ⟨m₀,l,frames⟩ := Frame.exists_frame pos
  refine ⟨m₀,l,fun m hm => ?_⟩
  obtain ⟨f,rfl,s⟩ := frames m hm
  obtain ⟨d,rfl,good⟩ := Design.choose s B.flatten
  obtain ⟨K,cap⟩ := pow_unbounded_of_one_lt d.C base_gt
  let F := 5*K+d.S
  obtain ⟨A,money⟩ := d.funding good
  obtain ⟨T,coarse⟩ := d.precision good F (by norm_num : (0:ℝ) < 1)
  have length (L : ℕ) : (d.f.path L).length = L+d.f.i := by rw [Frame.length,add_comm]
  obtain ⟨u,v,a,b,ed,loss,events⟩ :=
    d.e.select (M := A+T) length good.2.2.2.2.1 good.2.2.2.2.2.2
      (fun L l => d.estimates good (money L (by omega)))
  let W : Set ℕ := {L | A+T ≤ L ∧ d.e.selected (d.f.path L) d.q u v}
  let fam := d.family u v F W
  have result (L : ℕ) (h : L ∈ W) {ε : ℝ} (p : d.precise F L ε) :
      goodAt H B d.f.m fam L ε :=
    d.meets good bc cap (Nat.le_add_right ..) (Nat.le_add_left ..) a b ed loss
      (money L ((Nat.le_add_right ..).trans h.1)) p h.2
  refine ⟨fam,d.legal good a b ed,d.high good (money A le_rfl),?_,?_,?_⟩
  · intro N
    obtain ⟨L,h,t,u'⟩ := events N
    exact ⟨L,⟨t,u'⟩,h⟩
  · intro L h
    exact ⟨1,zero_lt_one,result L h (coarse L ((Nat.le_add_left ..).trans h.1))⟩
  · intro ε e
    obtain ⟨M,small⟩ := d.precision good F e
    exact ⟨M,fun L h l => result L h (small L l)⟩

end Collatz.Interchange
