module
public import StanleyM3.GeoRows.GroupZero

/-! Remove the affine factor on the least residue group. Its
nonconstant part raises the order, so the group sum cannot vanish
if the leading weighted moment is nonzero. -/
@[expose] public section
noncomputable section
namespace StanleyM3.GeoRows.Group
open Polynomial Finset Many
open scoped Classical
variable {m n k : ℕ} {x V Z J : Fin m → T} {G A : Finset (Fin m)} {l j : Fin m} {P : T}


theorem unmark (hu : ∀ i,(Z i).coeff 0≠0)
    (hz : ∀ i∈G,∀ j∈G, Z i-Z j=P*(x i-x j))
    (hl : ∀ A,Van n (part x (fun i => Z i*J i) G A)) (A : Finset (Fin m)) :
    Van n (part x J G A) := by
  refine A.strongDownwardInductionOn ?_ (part_bound A)
  intro A ih _
  by_cases h : G⊆A
  · rw [part_zero _ _ h];exact Van.zero _
  obtain ⟨l,hl₁,hl₂⟩ := not_subset.mp h
  have he := (hl A).sub ((ih (part_bound _) (ssubset_insert hl₂)).left P)
  rw [part_mark hl₁ hl₂ (fun i hi => hz i hi l hl₁),add_sub_cancel_right] at he
  exact he.cancel_unit (hu _)

theorem group_ne (hu : ∀ i,(Z i).coeff 0≠0) (hp : P.coeff 0=0)
    (hz : ∀ i∈G,∀ j∈G, Z i-Z j=P*(x i-x j))
    (ht : Tests x (fun i => Z i*J i) n 1 1)
    (hβ : edge x (fun i => Z i*J i) n 1≠0)
    (hmin : ∀ l∈G,∀ j∉G,value x l<value x j)
    (hl : l∈G) (hj : j∉G) : (∑ i ∈ G,J i)≠0 := by
  intro he
  have hs (A) := signed ht hβ hmin A
  have hv := unmark hu hz (fun A => (hs A).low) (insert l ∅)
  have hf : live G ∅ :=
    ⟨not_subset.mpr ⟨l,hl,notMem_empty _⟩,
      .inl (not_subset.mpr ⟨j,mem_compl.mpr hj,notMem_empty _⟩)⟩
  have hh := (hs ∅).strict hf
  rw [part_mark hl (notMem_empty _) (fun i hi => hz i hi l hl),part_empty,he,mul_zero,
    zero_add,coeff_low_mul hv,hp,zero_mul,zero_mul] at hh
  exact lt_irrefl _ hh

end StanleyM3.GeoRows.Group

namespace StanleyM3.GeoRows
open Polynomial Finset Many
open scoped Classical
variable {m n : ℕ} {x Z J : Fin m → T}

theorem repeated (hm : 4≤m) (hvar : ∃ i j,value x i≠value x j)
    (unit : ∀ i,(Z i).coeff 0≠0)
    (hZ : ∃ P : T,P.coeff 0=0 ∧ ∀ i j,value x i=value x j → Z i-Z j=P*(x i-x j))
    (hJ : ∀ r,r+1<m → (∑ i,J i*C (value x i)^r)=0)
    (hTest : Tests x (fun i => Z i*J i) n 1 1)
    (hβ : edge x (fun i => Z i*J i) n 1≠0) : Function.Injective (value x) := by
  obtain ⟨l,_,hmin⟩ := exists_min_image univ (value x) ⟨⟨0,by omega⟩,mem_univ _⟩
  let G := univ.filter fun i => value x i=value x l
  have hG (i) : i ∈ G ↔ value x i=value x l := by simp [G]
  have hm' (i) (hi : i∈G) (j) (hj : j∉G) : value x i<value x j := by
    rw [(hG i).mp hi]
    exact lt_of_le_of_ne (hmin j (mem_univ j)) (fun h => hj ((hG j).mpr h.symm))
  obtain ⟨j,hj⟩ : ∃ j,j∉G := by
    by_contra! h
    obtain ⟨a,b,hab⟩ := hvar
    exact hab (((hG a).mp (h a)).trans ((hG b).mp (h b)).symm)
  obtain ⟨P,hp,hz⟩ := hZ
  have hn := Group.group_ne unit hp
    (fun i hi j hj => hz i j (((hG i).mp hi).trans ((hG j).mp hj).symm))
    hTest hβ hm' ((hG l).mpr rfl) hj
  intro a b he
  exact by_contra fun hab => hn (Group.group_zero hJ hG hab he)

end StanleyM3.GeoRows
