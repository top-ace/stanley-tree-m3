module
public import StanleyM3.HFT.ConjugateMatch
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.High
open RTree Polynomial Unused
variable {r j n : ℕ} {x y z v : RTree}

open IntermediateField
variable {E : Type} [Field E] [CharZero E] {π : R →+* E}
variable {N Q : R[X]} {t : E}

variable {s t' : Multiset RTree}

def difference (r : ℕ) (x y : RTree) := if y.order = r then y.D - x.D else y.D

omit [CharZero E] in
theorem difference_dvd (r : ℕ) (x : RTree) (s : Multiset RTree)
    (hd : x.D.map π ∣ (s.map D).prod.map π) :
    x.D.map π ∣ (s.map (difference r x)).prod.map π := by
  let φ := Ideal.Quotient.mk (Ideal.span ({x.D.map π} : Set E[X]))
  have he (a : E[X]) : φ a = 0 ↔ x.D.map π ∣ a :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  rw [← he,Polynomial.map_multiset_prod] at hd ⊢
  rw [← hd,_root_.map_multiset_prod,_root_.map_multiset_prod]
  simp only [Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro y _
  simp only [Function.comp_apply,difference]
  split
  · rw [Polynomial.map_sub,map_sub,(he _).mpr (dvd_refl _),sub_zero]
  · rfl

variable [IsAlgClosed E]

theorem missing_left (d : Data π r j s t') (hb : r < 2*j) (hx : x ∈ s)
    (ho : x.order = r) (hm : Missing j x) :
    IsAlgebraic (lower π (j-1)) (π x.U) := by
  have hs : x ∈ s+t' := Multiset.mem_add.mpr (.inl hx)
  have hxs := short_of_max d.toSizes hs ho le_rfl
  apply trace_product d.ind d.lt d.pos (x.L_monic.map (coord π (j-1)))
    (by rw [x.L_monic.natDegree_map,L_degree,ho]) (t'.map (difference r x))
  · intro f hf
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hf
    have h := Multiset.mem_add.mpr (Or.inr hy : y ∈ s ∨ y ∈ t')
    apply matching_pair hxs hm ho d.lt hb (y := y)
      (fun e => Multiset.disjoint_left.mp d.disj hx (e ▸ hy))
    rcases d.split y h with ⟨he,hsy⟩|he
    · exact Or.inl ⟨he,hsy,common d x hs ho y h he⟩
    · exact Or.inr he
  · rw [core_coord π (short_missing hxs hm),← Polynomial.map_C,← Polynomial.map_add,← D_eq]
    apply difference_dvd
    rw [← d.eq]
    obtain ⟨s',e⟩ := Multiset.exists_cons_of_mem hx
    rw [e,Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul]
    exact dvd_mul_right _ _

theorem missing_constant (d : Data π r j s t') (hb : r < 2*j)
    (hx : x ∈ s+t') (ho : x.order = r) (hm : Missing j x) :
    IsAlgebraic (lower π (j-1)) (π x.U) := by
  rcases Multiset.mem_add.mp hx with hs|ht
  · exact missing_left d hb hs ho hm
  · exact missing_left (data_swap d) hb ht ho hm

/-- Section 3, the missing-child implication, in the translated coordinates. -/
theorem missing (d : Data π r j s t') (hb : r < 2*j)
    (hx : x ∈ s+t') (ho : x.order = r) (hm : Missing j x) :
    IsAlgebraic (lower π (j-1)) (π (translated r j x) + π (layer x.P (r-j)) * π (p j)) := by
  have hxs := short_of_max d.toSizes hx ho le_rfl
  have h1 := missing_form hxs (d.lt.trans_eq ho.symm) d.pos hm
  have h2 := congrArg (fun a : R[X] => a.coeff 0) h1
  rw [← map_mul] at h2
  simp only [A,D_eq,coeff_map,coeff_add,core_zero,coeff_C_zero,zero_add,theta,
    core_coeff ho d.lt.le,ho] at h2
  have h3 : translated r j x + layer x.P (r-j) * p j = x.U - cut (j-1) x.U := by
    change x.U = cut (j-1) x.U + _ + _ at h2
    linear_combination -h2
  rw [← map_mul,← map_add,h3,map_sub]
  exact (missing_constant d hb hx ho hm).sub (isAlgebraic_algebraMap (coord π (j-1) x.U))

end StanleyM3.HFT.High

namespace StanleyM3.HFT
open High Unused

theorem missingHFT {f : R} {r j : ℕ} {s t : Multiset RTree} {x : RTree}
    (hf : Factor f r) (b : Bags f r s t) (hs : Sizes r j s t)
    (hb : r < 2*j) (hx : x ∈ s+t) (ho : x.order = r) (hm : Missing j x) :
    let _ := hf.base_domain
    let _ := Unused.char_zero hf
    let π := (algebraMap (Kf f r) (AlgebraicClosure (Kf f r))).comp (toK f r)
    IsAlgebraic (lower π (j-1)) (π (translated r j x) + π (layer x.P (r-j)) * π (p j)) := by
  let _ := hf.base_domain
  let _ := Unused.char_zero hf
  let φ := algebraMap (Kf f r) (AlgebraicClosure (Kf f r))
  exact missing (from_bags hf b hs φ φ.injective) hb hx ho hm

end StanleyM3.HFT
