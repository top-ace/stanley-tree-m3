module
public import StanleyM3.HFT.ForceEquality
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch
variable {M D b B : ℕ}
variable [IsAlgClosed E] {P : (lower π (j-1))[X][X]}
variable {a : E}

theorem Frame.sized (f : Frame π r j k l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t)
    (hd : Direction M D k b j) (hp : 0 < b) (hr : r = M*b)
    (hw : Place.Base (lower π (j-1)) w) (htt : 1 < w t)
    (ha : IsAlgebraic (lower π (j-1)) a) (_ha' : a ≠ 0)
    (hu : w (π (p j)-a*t^b) < w t^b) (heq : (minpoly (lower π (j-1)) a).natDegree = D) :
    ∃ P, Reverse (lower π (j-1)) t (π (p j)) P ∧ P.natDegree ≤ reverseCap k ∧
      Box b (b*P.natDegree) P := by
  obtain ⟨P,hP⟩ := f.poly hx ht
  obtain ⟨h₁,h₂⟩ := f.sharp hx ht hP
  have hd' : P.natDegree ≤ reverseCap k := by unfold reverseCap; split <;> solve | exact h₁ | exact h₂ (by assumption)
  refine ⟨P,hP,hd',?_⟩
  obtain ⟨_,hD,_,_,hl⟩ := row_gap hd hp hr
  rcases hD.eq_or_lt with e|e
  · exact (exact_box hw htt ha hu hP.vanish hP.monic (by omega)).2
  have h := hP.box (f.cap hx ht)
  rwa [(hl e).2] at h

theorem Frame.transfer (f : Frame π r j k l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t)
    (hy : y ∈ l+m)
    (hd : Direction M D k b j) (hp : 0 < b) (hr : r = M*b)
    (hw : Place.Base (lower π (j-1)) w) (htt : 1 < w t)
    (ha : IsAlgebraic (lower π (j-1)) a) (ha' : a ≠ 0)
    (hu : w (π (p j)-a*t^b) < w t^b) (heq : (minpoly (lower π (j-1)) a).natDegree = D) : (y.D.map π).IsRoot t := by
  obtain ⟨hbj,hD,hl,hB,hB'⟩ := row_gap hd hp hr
  have hgg : Bstar M k b j + b*reverseCap k + slack b D (reverseCap k) < r := by
    rcases hD.eq_or_lt with e|e
    · rwa [slack,ite_eq_left e,add_zero,← e]
    have hh := (hB' e).1
    rw [Nat.mul_add] at hh
    rw [slack,ite_eq_right e.ne,show reverseCap k = D+1 by omega,Nat.mul_add]
    omega
  have hdD : 1 < D := by unfold Direction at hd; omega
  have hv : w (π (p j)) = w t^b := (near_parameter hw htt (y := t)
    (by rw [sub_self,map_zero]; exact zero_lt_one.trans htt) ha ha' hu).1
  have hv' := (one_lt_pow₀ htt hp.ne').trans_eq hv.symm
  have hyy := f.diff_bound hx hy hw htt hv' hv hd hr hp
  rw [eval_sub,IsRoot.def.mp ht,zero_sub,w.map_neg] at hyy
  have ho := only_max f.d f.sep f.hn hy
  obtain ⟨z,hz,hh⟩ := near_root (y.D_monic.map π) (hyy.trans_lt (show w t^Bstar M k b j <
      w t^(y.D.map π).natDegree by
    rw [y.D_monic.natDegree_map,y.D_degree,ho]
    exact pow_lt_pow_right₀ htt (by omega)))
  rw [w.map_sub_swap] at hh
  by_cases hn : z = t
  · exact hn ▸ hz
  have hL := forward_distance hw htt hh hn (hv.trans_lt (pow_lt_pow_right₀ htt hbj))
    (short_of_max f.d.toSizes hy ho le_rfl) ho hz
  obtain ⟨P,hP,hp',hb⟩ := f.sized hx ht hd hp hr hw htt ha ha' hu heq
  have hu' := (near_parameter hw htt hh ha ha' hu).2
  obtain ⟨Q,hQ,hq',hq⟩ := f.sized hy hz hd hp hr hw (htt.trans_eq (near_value hh).symm)
    ha ha' hu' heq
  exact (hn (force_equal hP hQ hp' hq' hD hl hdD hb hq hw htt ha ha' hu heq hp hh
    hL hyy hgg)).elim


theorem Frame.realise (f : Frame π r j k l m) (hx : x ∈ l+m) (hy : y ∈ l+m)
    (hd : Direction M D k b j) (hp : 0 < b) (hr : r = M*b)
    (hw : Place.Base (lower π (j-1)) w) {Y : E} (hY : 1 < w Y) (eu : π (p j) = Y^b)
    {c a : constants π j} (hc : c ≠ 0)
    (hl : w (π x.U - (c:E)*Y^r) < w Y^r)
    (ha : 1+c*a^M = 0) (heq : (minpoly (lower π (j-1)) a).natDegree = D) :
    ∃ t : E, 1 < w t ∧ w (π (p j)-(a:E)*t^b) < w t^b ∧
      (x.D.map π).IsRoot t ∧ (y.D.map π).IsRoot t := by
  have ho := only_max f.d f.sep f.hn hx
  let _ : IsAlgClosed (constants π j) := IsAlgClosure.isAlgClosed (lower π (j-1))
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ hp
  have he : z^r = -c := by
    rw [hr,mul_comm,pow_mul,hz,inv_pow]
    have h : -c * a^M = 1 := by rw [neg_mul,eq_neg_of_add_eq_zero_right ha,neg_neg]
    exact (eq_inv_of_mul_eq_one_left h).symm
  let ι := (constants π j).val
  have hz' : ι z ≠ 0 := by
    apply (map_ne_zero_iff ι ι.injective).mpr
    intro h
    rw [h,zero_pow (by have := f.hj; omega : r ≠ 0)] at he
    exact (neg_ne_zero.mpr hc) he.symm
  have ha' : ι a ≠ 0 := by
    apply (map_ne_zero_iff ι ι.injective).mpr
    intro h
    rw [h,zero_pow (by unfold Direction at hd; omega : M ≠ 0),mul_zero,add_zero] at ha
    exact one_ne_zero ha
  have hza : IsAlgebraic (lower π (j-1)) (ι z) := mem_algebraicClosure_iff.mp z.property
  have haa : IsAlgebraic (lower π (j-1)) (ι a) := mem_algebraicClosure_iff.mp a.property
  obtain ⟨t,ht,hh⟩ := root_from_lead (short_of_max f.d.toSizes hx ho le_rfl) ho
    (by decide : 0 < 1) (by rw [one_mul]; exact (row_gap hd hp hr).1) hw hY eu hza hz'
    (show (ι z)^r = -(c:E) by rw [← map_pow,he,map_neg]; rfl) (by rwa [one_mul])
  rw [pow_one,pow_one] at hh
  have hv : w (ι z * Y) = w Y := by rw [map_mul,unit_alg hw hza hz',one_mul]
  have htt := (near_value (hh.trans_eq hv.symm)).trans hv
  have ht' := hY.trans_eq htt.symm
  have hs := near_scale (unit_alg hw haa ha') (near_pow (hh.trans_eq hv.symm) b)
  rw [hv,mul_pow,← map_pow,hz,map_inv₀,← mul_assoc,mul_inv_cancel₀ ha',one_mul,
    ← eu,w.map_sub_swap,← htt] at hs
  rw [← minpoly.algHom_eq ι ι.injective] at heq
  exact ⟨t,ht',hs,ht,f.transfer hx ht hy hd hp hr hw ht' haa ha' hs heq⟩

end StanleyM3.HFT.Low
