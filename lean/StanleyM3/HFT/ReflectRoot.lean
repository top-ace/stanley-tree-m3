module
public import StanleyM3.HFT.DirectionIndex
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Branch
open Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {s t u v a b z : E} {j d r : ℕ} {A B : K[X]}

theorem poly_mem (P : K[X]) (s : E) : aeval s P ∈ K⟮s⟯ :=
  (mem_adjoin_simple_iff _ _).mpr ⟨P,1,by rw [map_one,div_one]⟩

theorem curve_lift (hs : (curve A B u v).IsRoot s) (hu : u ∈ K⟮s⟯) :
    ∃ G : K⟮s⟯[X], G.map (algebraMap K⟮s⟯ E) = curve A B u v := by
  have hv : v ∈ K⟮s⟯ := by
    rw [root_equation hs]
    exact neg_mem (add_mem (poly_mem _ _) (mul_mem hu (poly_mem _ _)))
  refine ⟨A.map (algebraMap K K⟮s⟯) +
    C (⟨u,hu⟩ : K⟮s⟯) * B.map (algebraMap K K⟮s⟯) + C (⟨v,hv⟩ : K⟮s⟯),?_⟩
  simp only [curve,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_map,← IsScalarTower.algebraMap_eq,IntermediateField.algebraMap_apply]

variable [CharZero K] [IsAlgClosed E]

/-- Reflect a root while preserving its entire polynomial parameter. The
minimal polynomial is taken over K(s), so both u and v remain fixed. -/
theorem reflect_root (hc : Cyclotomic K) (hw : Place.Base K w)
    (h : Shape A B j d) (hs : (curve A B u v).IsRoot s) (ht : (curve A B u v).IsRoot t)
    (hl : 1 < w s) (hu : u ∈ K⟮s⟯)
    (hb : ∀ y, (curve A B u v).IsRoot y → w y ≤ w s)
    (hr : 0 < r) (hz : z^r = 1) (he : w (z*s-t) < w s)
    {P : K[X]} (hp : aeval t P = u) :
    ∃ y, (curve A B u v).IsRoot y ∧ aeval y P = u ∧ w (z⁻¹*s-y) < w s := by
  obtain ⟨F,hf⟩ := curve_lift hs hu
  let H := K⟮s⟯
  have ht' : aeval t F = 0 := by rw [aeval_def,← eval_map,hf]; exact ht
  have htr : IsAlgebraic H t :=
    ⟨F,fun hz => (h.monic u v).1.ne_zero (by rw [← hf,hz,Polynomial.map_zero]),ht'⟩
  let g := minpoly H t
  let G := g.map (algebraMap H E)
  have hm : G.Monic := (minpoly.monic htr.isIntegral).map _
  have htG : G.IsRoot t := by rw [IsRoot.def,show G = g.map (algebraMap H E) from rfl,eval_map,← aeval_def]; exact minpoly.aeval H t
  have lift (y : E) (hy : G.IsRoot y) : (curve A B u v).IsRoot y ∧ aeval y P = u := by
    have hy' : aeval y g = 0 := by rw [aeval_def,← eval_map]; exact hy
    constructor
    · rw [← hf,IsRoot.def,eval_map,← aeval_def]
      exact aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd H t ht') hy'
    · have he' : aeval t (P.map (algebraMap K H) - C (⟨u,hu⟩ : H)) = 0 := by
        rw [map_sub,aeval_map_algebraMap,aeval_C,hp,IntermediateField.algebraMap_apply,sub_self]
      have hy'' := aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd H t he') hy'
      rwa [map_sub,aeval_map_algebraMap,aeval_C,IntermediateField.algebraMap_apply,sub_eq_zero] at hy''
  have h₁ := near_eval hm htG he (fun y hy => w.map_sub_le
    (by rw [map_mul,power_unit hr hz,one_mul]) (hb y (lift y hy).1))
  unfold G at h₁
  rw [eval_map,← aeval_def,invert_value hc hw hl hr hz,aeval_def,← eval_map] at h₁
  obtain ⟨y,hy,hy'⟩ := near_root hm h₁
  exact ⟨y,(lift y hy).1,(lift y hy).2,hy'⟩

theorem step_two (hc : Cyclotomic K) (hw : Place.Base K w) (h : Shape A B j d)
    {T : ℕ → E} (hi : Index w (curve A B u v) s z T) (hu : w u < w s^j)
    (i : ℕ) (hm : u ∈ K⟮T (i+1)⟯)
    {P : K[X]} (he : aeval (T (i+2)) P = u) :
    aeval (T i) P = u := by
  have next (k : ℕ) : w (z * T k - T (k+1)) < w s := by
    have e := near_scale hi.unit (hi.near k)
    rw [← mul_assoc,← pow_succ',w.map_sub_swap] at e
    exact near_chain e (hi.near _)
  have hs := hi.size (i+1)
  obtain ⟨y,hy,hey,hz⟩ := reflect_root hc hw h (hi.root (i+1)) (hi.root (i+2))
    (hi.large.trans_eq hs.symm) hm
    (fun t ht => root_size_le hw h (hi.large.trans_eq hs.symm) (by rw [hs]; exact hu) (hi.root _) ht) hi.degree hi.prim.pow_eq_one
    ((next (i+1)).trans_eq hs.symm) he
  have hn := near_scale (z := z⁻¹) (by rw [map_inv₀,hi.unit,inv_one]) (hi.near (i+1))
  rw [pow_succ',mul_assoc,inv_mul_cancel_left₀ (hi.prim.ne_zero hi.degree.ne')] at hn
  rw [hs] at hz
  have h₀ := near_chain hn hz
  obtain ⟨k,hk⟩ := hi.covers hw hy
  rw [← hk] at h₀
  have hk' := hi.same hw h₀
  have hki : T i = y := by
    obtain ⟨l,hl⟩ := hi.covers hw (hi.root i)
    have hl' := hi.near i
    rw [← hl] at hl'
    have hel := hi.same hw hl'
    have hkl := hi.prim.pow_inj k.isLt l.isLt (hk'.symm.trans hel)
    rw [← hl,← hk,hkl]
  rwa [hki]

end StanleyM3.HFT.Branch
