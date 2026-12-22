module
public import StanleyM3.HFT.LeadingDirections
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Branch
open Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {s t u v a b z : E} {j d r : ℕ} {A B : K[X]}

variable {f : E[X]} {T : ℕ → E}

structure Index (w : Valuation E Γ) (f : E[X]) (s z : E) (T : ℕ → E) : Prop where
  degree : 0 < f.natDegree
  prim : IsPrimitiveRoot z f.natDegree
  large : 1 < w s
  root : ∀ i, f.IsRoot (T i)
  near : ∀ i, w (z^i*s-T i) < w s

theorem Index.unit (h : Index w f s z T) : w z = 1 := power_unit h.degree h.prim.pow_eq_one w

theorem Index.size (h : Index w f s z T) (i : ℕ) : w (T i) = w s := by
  have hi := h.near i
  rw [w.map_sub_swap] at hi
  have he : w (z^i*s) = w s := by rw [map_mul,map_pow,h.unit,one_pow,one_mul]
  exact (near_value (hi.trans_eq he.symm)).trans he

theorem Index.same {K : Type} [Field K] [Algebra K E] (h : Index w f s z T)
    (hw : Place.Base K w) {i k : ℕ} (ht : w (z^i*s-T k) < w s) : z^i = z^k := by
  have he := h.near k
  rw [w.map_sub_swap] at he
  have hh := near_chain ht he
  have ha : IsAlgebraic K z := .of_pow h.degree (by rw [h.prim.pow_eq_one]; exact isAlgebraic_one)
  by_contra hn
  rw [← sub_mul,map_mul,unit_alg hw ((ha.pow _).sub (ha.pow _)) (sub_ne_zero.mpr hn),
    one_mul] at hh
  exact lt_irrefl _ hh

theorem Index.inject (h : Index w f s z T) (hw : Place.Base K w) :
    Function.Injective (fun i : Fin f.natDegree => T i.val) := by
  intro i k he
  change T i.val = T k.val at he
  exact Fin.ext (h.prim.pow_inj i.isLt k.isLt (h.same hw (he ▸ h.near i.val)))

theorem Index.covers (h : Index w f s z T) (hw : Place.Base K w) (ht : f.IsRoot t) :
    ∃ i : Fin f.natDegree, T i.val = t := by
  classical
  have hn := ne_zero_of_natDegree_gt h.degree
  let φ : Fin f.natDegree → f.roots.toFinset :=
    fun i => ⟨T i.val,Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (h.root _))⟩
  have hi : Function.Injective φ := fun _ _ e => h.inject hw (congrArg Subtype.val e)
  have hs := (hi.bijective_of_nat_card_le (by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,Nat.card_fin]
    exact f.roots.toFinset_card_le.trans f.card_roots')).2
  obtain ⟨i,he⟩ := hs ⟨t,Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ht)⟩
  exact ⟨i,congrArg Subtype.val he⟩

theorem Index.unique (h : Index w f s z T) (hw : Place.Base K w) (ht : f.IsRoot t)
    {i : ℕ} (hi : i < f.natDegree) (he : w (z^i*s-t) < w s) : t = T i := by
  obtain ⟨k,rfl⟩ := h.covers hw ht
  rw [h.prim.pow_inj hi k.isLt (h.same hw he)]

theorem indexing [IsAlgClosed E] [CharZero E] (hw : Place.Base K w) (h : Shape A B j d)
    (hs : 1 < w s) (hu : w u < w s ^ j) (hf : (curve A B u v).IsRoot s) :
    ∃ z T, Index w (curve A B u v) s z T := by
  have hp := Nat.add_pos_left h.hj d
  let : NeZero (j+d) := ⟨hp.ne'⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E (j+d)
  have hh (i : ℕ) := direction hw h hs hu hf (z := z^i)
    (by rw [← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow])
  choose T hT he using hh
  exact ⟨z,T,by rw [(h.monic u v).2]; exact hp,by rw [(h.monic u v).2]; exact hz,hs,hT,he⟩
end StanleyM3.HFT.Branch
