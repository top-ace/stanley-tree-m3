module
public import StanleyM3.HFT.Rotation
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch
variable [IsAlgClosed E] {P : (lower π (j-1))[X][X]}

theorem Frame.expansion (f : Frame π r j 3 l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t)
    (hw : Place.Base (lower π (j-1)) w) (htt : 1 < w t) (hu : w (π (p j)) ≤ 1) :
    Correction (lower π (j-1)) w t (π (p j)) r := by
  obtain ⟨P,hP⟩ := f.poly hx ht
  obtain ⟨hp,hr,A,hm,ha,hn,he⟩ := f.quadratic hx ht hP
  obtain ⟨hd,h₁,h₂⟩ := bounded_cubic hP (hP.box (f.cap hx ht)) hp hw htt hu
    (f.degree hx ht hP) hm ha hn he
  obtain ⟨c,b,i,hb,hi,hi',hh⟩ := first_term hP hw htt hu f.utr hp hd h₁ h₂
  exact ⟨c,b,i,hb,hi,by omega,hh⟩

theorem Frame.no_bounded (f : Frame π r j 3 l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t)
    (hw : Place.Base (lower π (j-1)) w) (htt : 1 < w t) (hu : w (π (p j)) ≤ 1) : False := by
  have hr : 0 < r := by have := f.hj; omega
  let : NeZero r := ⟨hr.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E r
  have hv : w (ζ*t) = w t := by rw [map_mul,power_unit hr hζ.pow_eq_one w,one_mul]
  have ho := only_max f.d f.sep f.hn hx
  have hsh := short_of_max f.d.toSizes hx ho le_rfl
  have hlt := hu.trans_lt (one_lt_pow₀ htt f.d.pos.ne')
  have ha := close_core hw htt hlt hsh ho
  have hb := close_core hw (htt.trans_eq hv.symm) (by rwa [hv]) hsh ho
  rw [hv,mul_pow,hζ.pow_eq_one,one_mul] at hb
  rw [w.map_sub_swap] at ha
  have he : w ((x.D.map π).eval (ζ*t)) < w t^(x.D.map π).natDegree := by
    rw [x.D_monic.natDegree_map,D_degree,ho,D_eq,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C]
    rw [IsRoot.def,D_eq,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C] at ht
    rw [eq_neg_of_add_eq_zero_right ht,← sub_eq_add_neg]
    exact near_chain hb ha
  obtain ⟨y,hy,he'⟩ := near_root (x.D_monic.map π) he
  rw [w.map_sub_swap] at he'
  have hly := (near_value (he'.trans_eq hv.symm)).trans hv
  exact rotation hw (lower_cyclotomic f.d.ind (by have := f.d.lt; omega)) htt hζ he'
    (f.expansion hx ht hw htt hu) (f.expansion hx hy hw (htt.trans_eq hly.symm) hu)

theorem Frame.sharp (f : Frame π r j k l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t)
    (hP : Reverse (lower π (j-1)) t (π (p j)) P) : P.natDegree ≤ k ∧ (k = 3 → P.natDegree ≤ 2) := by
  have h := f.degree hx ht hP
  refine ⟨h,fun hk => ?_⟩
  subst k
  by_contra! hd
  obtain ⟨_,_,A,hm,ha,_,he⟩ := f.quadratic hx ht hP
  obtain ⟨hm',hd'⟩ := roof_monic (limit r 3) hP.monic
  obtain ⟨c,hc⟩ := linear_leftover hm hm' he (by omega)
  obtain ⟨W,hw,htt,hu⟩ := f.lift_bounded hx ht hP hc
  exact f.no_bounded hx ht hw htt hu

end StanleyM3.HFT.Low
namespace StanleyM3.HFT
open Low RTree Unused Polynomial
variable {r j k : ℕ} {x : RTree} {l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] [IsAlgClosed E] {π : R →+* E} {t : E}

/-- Reverse branch, expressed by its generic point (t,u) and the kernel of
evaluation. The monic polynomial divides every relation at this point. -/
theorem reverse (f : Frame π r j k l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t) :
    ∃ P, Reverse (lower π (j-1)) t (π (p j)) P ∧
      P.natDegree ≤ k ∧ (k = 3 → P.natDegree ≤ 2) ∧
      (∀ F, val₂ F t (π (p j)) = 0 → P ∣ F) ∧
      (∀ W : ValuationSubring E, Place.Base (lower π (j-1)) W.valuation → 1 < W.valuation t →
        ∃ z, (P.map (along (lower π (j-1)) t)).IsRoot z ∧ 1 < W.valuation z) := by
  obtain ⟨P,hP⟩ := f.poly hx ht
  obtain ⟨hd,hs⟩ := f.sharp hx ht hP
  refine ⟨P,hP,hd,hs,fun _ e => rev_dvd hP.tr hP.monic hP.eqn e,fun W hw htt => ?_⟩
  rw [hP.eqn]
  exact some_unbounded hw htt f.utr hP.alg (f.cap hx ht)

end StanleyM3.HFT
