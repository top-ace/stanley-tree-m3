module
public import StanleyM3.HFT.MatchedRoots
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch

variable [IsAlgClosed E]

theorem Frame.impossible (f : Frame π r j k l m) (hx : x ∈ l+m) : False := by
  obtain ⟨W,hw,hu⟩ := infinity f.utr
  obtain ⟨t,ht⟩ := root_exists π x
  obtain ⟨y,hy,hne,ht'⟩ := root_partner f.d hx ht
  obtain ⟨F,eF,hF⟩ := width_lift (cross_width f.d f.sep f.hn hx hy ht ht')
  have hn : Bivariate.swap F ≠ 0 := by
    intro hz
    have h : F = 0 := by
      ext i b
      rw [← swap_coeff F,hz]; simp
    rw [h,Polynomial.map_zero] at eF
    exact f.different hx hy hne eF.symm
  have rel (z : E) (h : (x.D.map π).IsRoot z) (h' : (y.D.map π).IsRoot z) :
      val₂ (Bivariate.swap F) z (π (p j)) = 0 := by
    rw [val₂,swap_eval,eF,eval_sub,IsRoot.def.mp h,IsRoot.def.mp h',sub_self]
  obtain ⟨M,D,b,Y,c,hp,hr,hd,he,hY,_,hc,hl,_,a,a',ha,ha',h₁,h₂,hnm⟩ :=
    choose_branch f.d f.sep f.hj f.hn hx ht hw hu
  obtain ⟨z,hz,ez,rx,ry⟩ := f.realise hx hy hd hp hr hw hY he hc hl ha h₁
  obtain ⟨z',hz',ez',rx',ry'⟩ := f.realise hx hy hd hp hr hw hY he hc hl ha' h₂
  let ι := (constants π j).val
  rw [← minpoly.algHom_eq ι ι.injective a] at h₁ hnm
  rw [← minpoly.algHom_eq ι ι.injective a'] at h₂ hnm
  have hb := class_bound hn hw hz hz' (mem_algebraicClosure_iff.mp a.property)
    (mem_algebraicClosure_iff.mp a'.property) ez ez' h₁ h₂ hnm (rel z rx ry) (rel z' rx' ry')
  have hkk : k < 2*D := by
    rcases hd with ⟨_,rfl,rfl,_⟩|⟨_,rfl,rfl|rfl,_⟩|⟨_,rfl,rfl|rfl,_⟩ <;> decide
  exact hkk.not_ge (hb.trans hF)

end StanleyM3.HFT.Low
namespace StanleyM3.HFT
open Low High Unused

/-- Two different full-degree direction classes cannot both divide the
same highest form of a matching difference. -/
theorem resultant {f : R} {r j : ℕ} {l m : Multiset RTree}
    (hf : Factor f r) (b : Bags f r l m) (hs : Sizes r j l m)
    (h : 2*j < r) (ha : Attained r j l m) : False := by
  let _ := hf.base_domain
  let _ := Unused.char_zero hf
  let φ := algebraMap (Kf f r) (AlgebraicClosure (Kf f r))
  obtain ⟨k,hk⟩ := separateHFT hf b hs h ha
  have fr : Frame (φ.comp (toK f r)) r j k l m :=
    ⟨from_bags hf b hs φ φ.injective,hk,h,
      fun x ho => (map_ne_zero_iff φ φ.injective).mpr (b.nonzero x ho)⟩
  obtain ⟨x,hx,_⟩ := b.occurs
  exact fr.impossible hx

end StanleyM3.HFT
