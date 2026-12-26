module
public import StanleyM3.Gamma.Endpoint
public import StanleyM3.Pairing.Pair
public import StanleyM3.Obstruction.OneCut
@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open StanleyM3.Path (CommonUpper Failure Table)

namespace Frame
variable (p : Frame g x y q w)
include p

/-- Simultaneous induction up to the next potential endpoint. At each
position the strict inequality j < q is earned before the next step. -/
theorem interval (sg : Segment g b) (hs : k ≤ b) (hq : b < q)
    (he : b+k ≤ (m-2)*k) (hl : Level (l+h) k b) :
    Segment g (b+k) ∧ b+k < q ∧ Level (l+h) k (b+k) := by
  have walk (i : ℕ) (hi : i ≤ k) :
      CommonUpper (l+h) (b+i) ∧ b+i < q ∧ Level (l+h) k (b+i) := by
    induction i with
    | zero => exact ⟨sg.common,hq,hl⟩
    | succ i ih =>
      obtain ⟨hc,hq',hl'⟩ := ih (by omega)
      have hg : Gate g x y q w b (b+(i+1)) :=
        ⟨p,sg,by rwa [show b+(i+1)-1=b+i by omega],hs,by omega,by omega,by omega,by omega⟩
      refine ⟨hg.all_upper,hg.earlier_q,fun d hd => ?_⟩
      rcases hd.eq_or_lt with he|hd
      · rw [he]; exact hg.extend_all
      exact hl' _ (by omega)
  obtain ⟨hv,ht,hu⟩ := walk k le_rfl
  have hg : Gate g x y q w b (b+k) :=
    ⟨p,sg,fun i hi => hv i (by omega),hs,by have := g.positive;omega,le_rfl,he,ht.le⟩
  exact ⟨⟨hg.half,hv,hg.force rfl hu⟩,ht,hu⟩

theorem path (i : ℕ) (hi : i+1 ≤ m-2) :
    Segment g ((i+1)*k) ∧ (i+1)*k < q ∧ Level (l+h) k ((i+1)*k) := by
  induction i with
  | zero =>
    rw [zero_add,one_mul]
    exact ⟨g.onepair.2.1,p.above,base_level g⟩
  | succ i ih =>
    obtain ⟨sg,ht,hv⟩ := ih (by omega)
    rw [Nat.succ_mul]
    have hh := Nat.mul_le_mul_right k hi
    rw [Nat.succ_mul] at hh
    exact p.interval sg (by rw [Nat.succ_mul];omega) ht hh hv

theorem impossible : False := by
  have hm := g.onepair.1
  have hh := (p.path (m-3) (by omega)).1
  rw [show m-3+1=m-2 by omega] at hh
  exact g.onepair.2.2.1 hh

end Frame

/-- Shared upper remainders are impossible, including a missing mark.
No order bound beyond the first failure is assumed. -/
theorem exclude (p : Pair a m s l h u v) (hf : Failure a (l+h) k) (ht : Table (l+h) a)
    (hc : Common (l+h) (fun t => Path.code t k)) : False := by
  obtain ⟨he,hh,_⟩ := Pairing.pair p hf ht hc
  subst v
  obtain ⟨g⟩ := Shared.normalize (a:=a) (m:=m) (s:=s) (u:=u) ⟨p,hf,hc⟩ hh
  obtain ⟨_,_,_,_,fr⟩ := frame g ht
  exact fr.impossible

theorem gamma (p : Comparison a m s c l h u v) (hf : Failure a (l+h) k) :
    ¬ Common (l+h) (fun t => Path.code t k) :=
  exclude p.toPair hf (Obstruction.onecut p)


end StanleyM3.Gamma
