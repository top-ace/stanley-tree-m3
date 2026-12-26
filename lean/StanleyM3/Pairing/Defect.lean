module
public import StanleyM3.Pairing.EarlierMark

/-! Choose the first varying upper tree and the last earlier position.
The first varying weight of that tree is bounded by the size of the
intervening segment, including when the earlier position is the root. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open scoped Classical
variable {t : ℕ}

def upperLayer (j t : ℕ) (x : RTree) := layer (upper x j).P t

structure Defect (a m s k j b t : ℕ) (l h u : Multiset RTree) : Prop extends
    Unmatched a m s k l h u where
  table : Table (l+h) a
  later : k < j
  cap : (m-1)*j ≤ m*k
  commonBefore : CommonUpper (l+h) (j-1)
  last : ∀ x ∈ l+h, Consecutive x b j
  tpos : 0 < t
  shortSegment : t < j-b
  initialSame : ∀ i < t, Common (l+h) (upperLayer j i)
  initialVaries : ¬ Common (l+h) (upperLayer j t)

namespace Unmatched
variable (w : Unmatched a m s k l h u)
include w

theorem varying_upper : ∃ j, k < j ∧ (m-1)*j ≤ m*k ∧ CommonUpper (l+h) (j-1) ∧
    ¬ Common (l+h) (fun x => code x j) := by
  classical
  have hex : ∃ j, 0 < j ∧ ¬ Common (l+h) (fun x => code x j) := by
    by_contra! hh
    exact w.limit fun j _ hj => hh j hj
  let j := Nat.find hex
  have hj : 0 < j ∧ ¬ Common (l+h) (fun x => code x j) := Nat.find_spec hex
  have hu (i) (hi : i < j) (hp : 0 < i) : Common (l+h) (fun x => code x i) :=
    not_not.mp fun hn => Nat.find_min hex hi ⟨hp,hn⟩
  have hle : j ≤ m*k/(m-1) := by
    by_contra! he
    exact w.limit (fun i hi => hu i (hi.trans_lt he))
  have hm := w.three
  exact ⟨j,lt_of_not_ge (fun he => hj.2 (w.upper j he hj.1)),
    by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hle,
    fun i hi => hu i (by omega),hj.2⟩

theorem defect (ht : Table (l+h) a) :
    ∃ j b t, Defect a m s k j b t l h u := by
  classical
  obtain ⟨j,hj,hc,hu,hv⟩ := w.varying_upper
  have hm := w.three
  have hk := w.positive
  have hb : 2*j < a :=
    (Nat.mul_le_mul_right j (show 2 ≤ m-1 by omega)).trans_lt (hc.trans_lt w.narrow)
  unfold Common at hv
  push Not at hv
  obtain ⟨x,hx,y,hy,hne⟩ := hv
  have he : Present x j ↔ Present y j := iff_of_eq (ht.present w.maximal hb x hx y hy)
  have hp : Present x j := by
    by_contra h0
    exact hne (code_eq_iff.mpr ⟨he,fun h => (h0 h).elim⟩)
  have hdiff : upper x j ≠ upper y j := fun e => hne (code_eq_iff.mpr ⟨he,fun _ => e⟩)
  obtain ⟨b,hb'⟩ := previous hp (by omega)
  have hl (z) (hz : z ∈ l+h) : Consecutive z b j :=
    ht.consecutive w.maximal hb hx hz hb'
  have hx₀ := w.maximal x hx
  have hs := (hu.same hx hy (hx₀.trans (w.maximal y hy).symm)).mono
    (show b ≤ j-1 by have := hb'.2.2.1; omega)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,⟨i,_,hi,_,hn,_⟩,_⟩ :=
    StanleyM3.Path.path hs hb' (hl y hy) (by omega) hdiff
  have hex : ∃ d, ¬ Common (l+h) (upperLayer j d) := by
    refine ⟨i,fun he => hn.2 ?_⟩
    rw [StanleyM3.Path.layer_sub]
    exact sub_eq_zero.mpr (he x hx y hy)
  have hi' : ¬ Common (l+h) (upperLayer j i) := by
    intro he
    apply hn.2
    rw [StanleyM3.Path.layer_sub]
    exact sub_eq_zero.mpr (he x hx y hy)
  have hpos : 0 < Nat.find hex := Nat.pos_of_ne_zero (fun h0 => by
    have hz := Nat.find_spec hex
    rw [h0] at hz
    exact hz (fun _ _ _ _ => by simp [upperLayer,P_zero]))
  exact ⟨j,b,Nat.find hex,w,ht,hj,hc,hu,hl,hpos,
    (Nat.find_min' hex hi').trans_lt hi,
    fun _ hd => not_not.mp (Nat.find_min hex hd),Nat.find_spec hex⟩

end Unmatched

namespace Defect
variable (w : Defect a m s k j b t l h u)
include w

theorem half : 2*j < a :=
  (Nat.mul_le_mul_right j (show 2 ≤ m-1 by have := w.three; omega)).trans_lt
    (w.cap.trans_lt w.narrow)

theorem present (hx : x ∈ l+h) : Present x j := (w.last x hx).2.1

theorem previous_le (hx : x ∈ l+h) (hi : i < j) (hp : Present x i) : i ≤ b := by
  by_contra! hn
  exact (w.last x hx).2.2.2 i hn hi hp

theorem earlier_le : earlierIndex k s ≤ b := by
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  exact w.previous_le hx' (by unfold earlierIndex; have := w.later; omega) (w.earlier_present hx')

theorem width : (m-1)*(j-k) ≤ k := by
  rw [Nat.mul_sub]
  have hc := w.cap
  have hm : m*k=(m-1)*k+k := by
    have := w.three
    rw [← Nat.succ_mul,show (m-1).succ = m by omega]
  omega

end Defect
end StanleyM3.Pairing

