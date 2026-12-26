module
public import StanleyM3.GeoRows.GroupSign

/-! Repeated residues allow one factor to be discarded in the
polynomial isolating a fixed residue. Hence the low moments force
the sum on each residue group to vanish identically. -/
@[expose] public section
noncomputable section
namespace StanleyM3.GeoRows.Group
open Polynomial Finset Many
open scoped Classical
variable {m n k : ℕ} {x V Z J : Fin m → T} {G A : Finset (Fin m)} {l j : Fin m} {P : T}

variable {γ : Fin m → ℚ} {a b : Fin m}

theorem erase_eq_zero (hJ : ∀ r,r+1<m → (∑ i,J i*C (γ i)^r)=0)
    (h : k+A.card+1<m) :
    eraseSum (fun i => C (γ i)) J A k=0 := by
  induction A using Finset.induction_on generalizing k with
  | empty => rw [erase_empty];exact hJ k (by simpa using h)
  | @insert t A ht ih =>
    rw [card_insert_of_notMem ht] at h
    rw [erase_step _ _ _ ht,ih (by omega),ih (by omega),mul_zero,sub_zero]

theorem group_zero (hJ : ∀ r,r+1<m → (∑ i,J i*C (γ i)^r)=0)
    (hG : ∀ i, i ∈ G ↔ γ i=γ l)
    (hab : a≠b) (he : γ a=γ b) : (∑ i ∈ G,J i)=0 := by
  let A := Gᶜ.erase a
  have hl := (hG l).mpr rfl
  have ht : ∃ t ∈ G,a≠t := by
    by_cases h : a=l
    · exact ⟨b,(hG b).mpr (he.symm.trans (congrArg γ h)),hab⟩
    exact ⟨l,hl,h⟩
  obtain ⟨t,ht,hn⟩ := ht
  have ha : A ⊆ omitTwo a t := by
    intro i hi
    obtain ⟨hi,hg⟩ := mem_erase.mp hi
    exact mem_erase.mpr ⟨fun h => mem_compl.mp hg (h.symm ▸ ht),
      mem_erase.mpr ⟨hi,mem_univ _⟩⟩
  have hz := erase_eq_zero hJ (by have := card_le_card ha;have := card_omit hn;omega :
    0+A.card+1<m)
  let f (i : Fin m) : T := ∏ j ∈ A,(C (γ i)-C (γ j))
  have hv (i) (hi : i∉G) : f i=0 := by
    by_cases h : i=a
    · subst i
      have hb : b ∈ A := mem_erase.mpr ⟨hab.symm,
        mem_compl.mpr (fun hb => hi ((hG a).mpr (he.trans ((hG b).mp hb))))⟩
      exact prod_eq_zero hb (by rw [he,sub_self])
    exact prod_eq_zero (mem_erase.mpr ⟨h,mem_compl.mpr hi⟩) (sub_self _)
  have hnz : f l≠0 := by
    apply prod_ne_zero_iff.mpr
    intro j hj
    apply sub_ne_zero.mpr
    exact C_injective.ne (fun h => mem_compl.mp (mem_erase.mp hj).2 ((hG j).mpr h.symm))
  apply mul_right_cancel₀ hnz
  rw [zero_mul,sum_mul,← hz,eraseSum]
  simp only [pow_zero,mul_one]
  refine Eq.trans (sum_congr rfl ?_) (sum_subset (subset_univ G) ?_)
  · intro i hi
    rw [(hG i).mp hi]
  intro i _ hi
  exact mul_eq_zero_of_right _ (hv i hi)

end StanleyM3.GeoRows.Group
