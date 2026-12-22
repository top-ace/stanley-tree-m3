module
public import StanleyM3.HFT.MixedPartners
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Half
open High Unused RTree Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {r j i n : ℕ} {u v t s z : E} {A B N P Q : K[X]}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}

theorem adjacent [CharZero K] (hc : Cyclotomic K) (hw : Place.Base K w)
    (hj : 0 < j) (hu : Transcendental K u) (hs : 1 < w s)
    (hz : IsPrimitiveRoot z (2*j)) (ht : w (z*s-t) < w s)
    (h₁ : Mixed K u s j) (h₂ : Mixed K u t j) : False := by
  obtain ⟨B,N,hm,hd,hn,he,hr⟩ := h₁
  obtain ⟨B',N',hm',hd',hn',he',hr'⟩ := h₂
  have hp : 0 < 2*j := by omega
  have hv : w (z*s) = w s := by rw [map_mul,power_unit hp hz.pow_eq_one,one_mul]
  have hl : 1 < w t := hs.trans_eq (hv.symm.trans
    (near_value ((w.map_sub_swap _ _).trans_lt (ht.trans_eq hv.symm))).symm)
  rcases lt_or_ge 1 (w u) with h|h
  · have ha := top_phase hw hs h hm hd hn he
    have hb := top_phase hw hl h hm' hd' hn' he'
    have hh := (ha.compare hw hs hp hz.pow_eq_one ht hb).2
    rw [div_one,map_one] at hh
    have := Nat.le_of_dvd hj (hz.dvd_of_pow_eq_one j hh)
    omega
  obtain ⟨_,_,_,hi,hi',ha⟩ := bounded_phase hw hs hj hu h hm hd hn he hr
  obtain ⟨_,_,_,hn,_,hb⟩ := bounded_phase hw hl hj hu h hm' hd' hn' he' hr'
  exact short_phase hc hw hs hj hz ht ha hb hi hi' hn

theorem mixed_constant [CharZero K] [CharZero E] [IsAlgClosed E]
    (hc : Cyclotomic K) (hj : 0 < j) (hu : Transcendental K u)
    (hm : A.Monic) (hd : A.natDegree = 2*j)
    (all : ∀ t, Transcendental K t → (A.map (algebraMap K E) + C v).IsRoot t →
      Mixed K u t j) : IsAlgebraic K v := by
  by_contra hn
  have h : Shape A (X^j) j j :=
    ⟨hj,hj,hm,monic_X_pow _,by rw [hd,two_mul],natDegree_X_pow _⟩
  have e : curve A (X^j) (0 : E) v = A.map (algebraMap K E)+C v := by simp [curve]
  have ht (t : E) (h₁ : (curve A (X^j) 0 v).IsRoot t) : Transcendental K t := by
    intro ha
    apply hn
    rw [root_equation h₁,zero_mul,add_zero]
    exact (algebraic_eval ha A).neg
  have hp : (curve A (X^j) (0:E) v).degree ≠ 0 := by
    rw [degree_eq_natDegree (h.monic _ _).1.ne_zero,(h.monic _ _).2]
    exact_mod_cast (show j+j ≠ 0 by omega)
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_root _ hp
  obtain ⟨W,hw,hl⟩ := infinity (ht s hs)
  let : NeZero (2*j) := ⟨by omega⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E (2*j)
  obtain ⟨t,h₁,h₂⟩ := direction hw h hl (by rw [map_zero]; exact pow_pos (zero_lt_one.trans hl) j)
    hs (z := z) (by rw [← two_mul,hz.pow_eq_one])
  exact adjacent hc hw hj hu hl hz h₂ (all _ (ht s hs) (e ▸ hs)) (all _ (ht t h₁) (e ▸ h₁))

variable [CharZero E] {π : R →+* E} {x y Z V Y W : RTree}
variable {l m : Multiset RTree}

theorem missing_algebraic [IsAlgClosed E] (d : Data π (2*j) j l m)
    (hx : x ∈ l+m) (ho : x.order = 2*j) (h : Missing j x) :
    IsAlgebraic (lower π (j-1)) (constant π j x) := by
  apply mixed_constant (lower_cyclotomic d.ind ((Nat.sub_le _ _).trans_lt d.lt))
    d.pos (independent_variable d.ind d.pos d.lt) ((monic_A j x).map (coord π (j-1)))
    (by rw [(monic_A j x).natDegree_map,deg_A,ho])
  intro t ht he
  have eq := plain_form π ho (short_of_max d.toSizes hx ho le_rfl) h
  exact mixed_all d hx ho h ht (eq ▸ he)
end StanleyM3.HFT.Half
