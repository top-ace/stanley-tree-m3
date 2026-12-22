module
public import StanleyM3.HFT.LiftDirection
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch
variable [IsAlgClosed E] {P : (lower π (j-1))[X][X]}

theorem Frame.oct (f : Frame π r j 3 l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t)
    (hw : Place.Base (lower π (j-1)) w) (hu : 1 < w (π (p j))) :
    0 < limit r 3 ∧ r = 8*limit r 3 ∧ 1 < w t ∧ w (π (p j)) = w t^(limit r 3) ∧
    ∃ a : E, IsAlgebraic (lower π (j-1)) a ∧ a ≠ 0 ∧
      w (π (p j)-a*t^(limit r 3)) < w t^(limit r 3) ∧
      (minpoly (lower π (j-1)) a).natDegree = 2 := by
  obtain ⟨M,D,b,Y,c,hb,hr,hd,he,hY,hv,hne,hl,hdeg⟩ :=
    choose_branch f.d f.sep f.hj f.hn hx ht hw hu
  obtain ⟨rfl,rfl,hb'⟩ := (row_bound hd hr).2 rfl
  subst b
  have heq : w (π (p j)) = w t^limit r 3 := by rw [he,map_pow,hv]
  have htt := hY.trans_eq hv.symm
  have ha := exchange (f.tr hx ht) (joint_alg f.d f.sep f.hn hx ht)
  obtain ⟨a,hal,hn,hh⟩ := residue_ratio hw htt ha heq
  refine ⟨hb,hr,htt,heq,a,hal,hn,hh,?_⟩
  have ho := only_max f.d f.sep f.hn hx
  have hl' := close_core hw htt (((scale f.d f.sep f.hn).2 _ w hw hu x hx).2 t ht).2
    (short_of_max f.d.toSizes hx ho le_rfl) ho
  rw [IsRoot.def,D_eq,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C] at ht
  rw [eq_neg_of_add_eq_zero_left ht,hv,← neg_add',w.map_neg,add_comm,← sub_neg_eq_add] at hl'
  rw [w.map_sub_swap] at hl'
  have hz : w (t^(limit r 3*8) - -(c:E)*(π (p j))^8) < w t^(limit r 3*8) := by
    rw [he,← pow_mul,mul_comm (limit r 3) 8,← hr,hv,neg_mul,sub_neg_eq_add,add_comm]
    rw [show (c:E)*Y^r+t^r = -((π x.U-(c:E)*Y^r)+(-π x.U-t^r)) by ring,w.map_neg]
    exact (w.map_add _ _).trans_lt (max_lt hl hl')
  have hx' := transfer_lead hw htt hal (mem_algebraicClosure_iff.mp c.property) hh hz
  let a' : constants π j := ⟨_,mem_algebraicClosure_iff.mpr hal⟩
  have hh' : 1 + c*a'^8 = 0 := by
    apply (algebraMap (constants π j) E).injective
    rw [map_add,map_one,map_mul,map_pow,map_zero]
    exact hx'
  have hd' := eight_degree (lower_cyclotomic f.d.ind (by have := f.d.lt; omega : j-1 < r)) hdeg hh'
  rw [← minpoly.algHom_eq (constants π j).val (constants π j).val.injective] at hd'
  exact hd'


theorem Frame.lift_bounded (f : Frame π r j 3 l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t)
    (hP : Reverse (lower π (j-1)) t (π (p j)) P) {c : lower π (j-1)}
    (hc : (roof (limit r 3) (limit r 3*P.natDegree) P).IsRoot c) :
    ∃ W : ValuationSubring E, Place.Base (lower π (j-1)) W.valuation ∧
      1 < W.valuation t ∧ W.valuation (π (p j)) ≤ 1 := by
  obtain ⟨W,hw,htt,hu⟩ := hP.lift (hP.box (f.cap hx ht)) hc
  refine ⟨W,hw,htt,le_of_not_gt fun hb => ?_⟩
  obtain ⟨_,_,_,_,a,ha,_,hh,hd⟩ := f.oct hx ht hw hb
  rw [W.valuation.map_sub_swap] at hu
  have e := near_chain hu hh
  rw [← sub_mul,map_mul,map_pow] at e
  have hn : algebraMap (lower π (j-1)) E c ≠ a := by
    intro he
    have := minpoly.natDegree_eq_one_iff.mpr
      (show a ∈ (algebraMap (lower π (j-1)) E).range from ⟨c,he⟩)
    omega
  rw [unit_alg hw ((isAlgebraic_algebraMap c).sub ha) (sub_ne_zero.mpr hn),one_mul] at e
  exact lt_irrefl _ e

theorem Frame.quadratic (f : Frame π r j 3 l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t)
    (hP : Reverse (lower π (j-1)) t (π (p j)) P) :
    0 < limit r 3 ∧ r = 8*limit r 3 ∧
      ∃ Q : (lower π (j-1))[X], Q.Monic ∧ Q.natDegree = 2 ∧ Q.coeff 0 ≠ 0 ∧
        Q ∣ roof (limit r 3) (limit r 3*P.natDegree) P := by
  obtain ⟨W,hw,hu⟩ := infinity f.utr
  obtain ⟨hp,hr,htt,_,a,ha,hn,hh,hd⟩ := f.oct hx ht hw hu
  refine ⟨hp,hr,_,minpoly.monic ha.isIntegral,hd,?_,hP.leading (hP.box (f.cap hx ht)) hw htt ha hh⟩
  exact minpoly.coeff_zero_ne_zero ha.isIntegral hn

end StanleyM3.HFT.Low
