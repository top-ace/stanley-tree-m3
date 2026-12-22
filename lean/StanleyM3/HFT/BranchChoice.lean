module
public import StanleyM3.HFT.LeadingScalar
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch

variable [IsAlgClosed E]

theorem joint_alg (d : Data π r j l m) (h : Separated r j k l m)
    (hn : ∀ x : RTree, x.order = r → π x.U ≠ 0)
    (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t) :
    IsAlgebraic (lower π (j-1))⟮π (p j)⟯ t := by
  obtain ⟨y,hy,hne,ht'⟩ := root_partner d hx ht
  have ho := only_max d h hn hx
  have ho' := only_max d h hn hy
  have hl := low_delta (short_of_max d.toSizes hx ho le_rfl) (short_of_max d.toSizes hy ho' le_rfl)
    ho ho' d.lt (common d x hx ho y hy ho')
  let F := (lower π (j-1))⟮π (p j)⟯
  have he : (y.D-x.D).map π ∈ lifts (algebraMap F E) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    rw [coeff_map]
    have e : cut j ((y.D-x.D).coeff i) = (y.D-x.D).coeff i := hl.coeff i
    exact ⟨⟨_,low_adjoin π j (e ▸ low_mem π j ((y.D-x.D).coeff i))⟩,rfl⟩
  obtain ⟨P,hP⟩ := (mem_lifts _).mp he
  refine ⟨P,?_,?_⟩
  · intro e
    rw [e,Polynomial.map_zero] at hP
    have eh := low_equal d.ind d.lt hl (show LowPoly (j+1) 0 from Polynomial.map_zero _)
      (hP.symm.trans (Polynomial.map_zero _).symm)
    exact hne (barred_injective (congrArg (Polynomial.map barR) (sub_eq_zero.mp eh).symm))
  rw [← eval_map_algebraMap,hP,Polynomial.map_sub,eval_sub,IsRoot.def.mp ht,IsRoot.def.mp ht',sub_self]

theorem choose_branch (d : Data π r j l m) (h : Separated r j k l m)
    (hj : 2*j < r) (hn : ∀ x : RTree, x.order = r → π x.U ≠ 0)
    (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t)
    (hw : Place.Base (lower π (j-1)) w) (hu : 1 < w (π (p j))) :
    ∃ (M d p : ℕ) (y : E) (c : constants π j), 0 < p ∧ r = M*p ∧
      Direction M d k p j ∧ π (StanleyM3.p j) = y^p ∧ 1 < w y ∧ w t = w y ∧ c ≠ 0 ∧
      w (π x.U - (c:E)*y^r) < w y^r ∧ RootDegrees (lower π (j-1)) c M d := by
  obtain ⟨hall,hs⟩ := scale d h hn
  have ho := (hall _ hx).1
  obtain ⟨hl,hb⟩ := (hs Γ w hw hu x hx).2 t ht
  obtain ⟨p,q,Y,b,hp,hq,hco,eu,hY,hv,ha,hne,hnear⟩ :=
    leading_scalar hw hu (joint_alg d h hn hx ht) hl
  have hs' : p < q*j := (pow_right_strictMono₀ hY).lt_iff_lt.mp (by
    rw [pow_mul,← hv,← map_pow,← eu]; exact hb)
  let c : constants π j := ⟨-(b^r),mem_algebraicClosure_iff.mpr (ha.pow r).neg⟩
  have hc : c ≠ 0 := fun h => neg_ne_zero.mpr (pow_ne_zero r hne) (congrArg Subtype.val h)
  have hh : w (π x.U - (c:E)*Y^(q*r)) < w Y^(q*r) := by
    have he := close_core hw hl hb (short_of_max d.toSizes hx ho le_rfl) ho
    have e := near_pow ((w.map_sub_swap _ _).trans_lt hnear) r
    rw [w.map_sub_swap] at e
    have e' := near_chain he e
    rw [hv,← pow_mul,mul_pow,← pow_mul] at e'
    rw [IsRoot.def,D_eq,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C] at ht
    change w (π x.U - -(b^r)*Y^(q*r)) < _
    rw [eq_neg_of_add_eq_zero_right ht,neg_mul,← neg_sub',w.map_neg]
    exact e'
  obtain ⟨hq',hr,hd,he⟩ := directions_at_infinity d hx hall hj hp hq hco hs' hw hY eu hc hh rfl rfl
  rw [hq',one_mul] at hh
  rw [hq',pow_one] at hv
  exact ⟨_,_,p,Y,c,hp,hr,hd,eu,hY,hv,hc,hh,he⟩

end StanleyM3.HFT.Low
