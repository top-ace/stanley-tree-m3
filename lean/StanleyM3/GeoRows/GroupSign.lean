module
public import StanleyM3.GeoRows.GroupSlice

/-! The least residue gives a positive coefficient gap.  After
orienting the outside factors, all first coefficients have the sign of
the same boundary value, with a strict inequality for the empty set. -/
@[expose] public section
noncomputable section
namespace StanleyM3.GeoRows.Group
open Polynomial Finset Many
open scoped Classical
variable {m n k : ℕ} {x V Z J : Fin m → T} {G A : Finset (Fin m)} {l j : Fin m} {P : T}


def live (G A : Finset (Fin m)) :=
  ¬G ⊆ A ∧ (¬Gᶜ ⊆ A ∨ A.card+1=m)

theorem live_step (hl : l∈G) (hj : j∉G) (hl' : l∉A) (hj' : j∉A) :
    live G (insert l A) ∨ live G (insert j A) := by
  have hn : j ≠ l := by rintro rfl;exact hj hl
  have h₁ : ¬G ⊆ insert j A :=
    not_subset.mpr ⟨l,hl,by simp [hn.symm,hl']⟩
  have h₂ : ¬Gᶜ ⊆ insert l A :=
    not_subset.mpr ⟨j,mem_compl.mpr hj,by simp [hn,hj']⟩
  by_cases hi : G ⊆ insert l A
  · by_cases he : Gᶜ ⊆ insert j A
    · have ht : insert l (insert j A)=univ := by
        apply eq_univ_of_forall
        intro i
        by_cases h : i∈G
        · exact insert_subset_insert l (subset_insert j A) (hi h)
        exact mem_insert_of_mem (he (mem_compl.mpr h))
      refine .inr ⟨h₁,.inr ?_⟩
      rw [← card_insert_of_notMem (by simp [hn.symm,hl'] : l ∉ insert j A),ht,
        card_univ,Fintype.card_fin]
    exact .inr ⟨h₁,.inl he⟩
  exact .inl ⟨hi,.inl h₂⟩

structure Signed (x V : Fin m → T) (n : ℕ) (G A : Finset (Fin m)) : Prop where
  low : Van n (part x V G A)
  weak : 0 ≤ (part x V G A).coeff n*front x V n G
  strict : live G A → 0 < (part x V G A).coeff n*front x V n G

theorem signed_boundary (ht : Tests x V n 1 1) (hβ : edge x V n 1≠0)
    (h : ¬G ⊆ A) (he : Gᶜ ⊆ A) : Signed x V n G A := by
  have hl : Van n (part x V G A) := by
    rw [part_full x V he]
    exact (ht.erase_all ..).left _
  have hc := part_small h
  by_cases hf : A.card+1=m
  · have hp : 0 < (part x V G A).coeff n*front x V n G := by
      rw [part_full _ _ he,coeff_low_mul (ht.erase_all ..),coeff_C_zero,
        ht.erase_front (by decide) (by omega)]
      exact mul_self_pos.mpr (front_ne G hβ)
    exact ⟨hl,hp.le,fun _ => hp⟩
  have hv : Van (n+1) (part x V G A) := by
    rw [part_full x V he]
    exact (ht.erase_low (by omega)).left _
  exact ⟨hl,by rw [hv.at_zero (Nat.lt_succ_self _),zero_mul],fun hy =>
    (hf (hy.2.resolve_left (not_not.mpr he))).elim⟩

theorem signed_step (hl : l∈G) (hj : j∉G) (hl' : l∉A) (hj' : j∉A)
    (hp : value x l < value x j)
    (hi : Signed x V n G (insert l A)) (ho : Signed x V n G (insert j A)) :
    Signed x V n G A := by
  have hh := part_add x V hl hj hl' hj'
  have hx : 0 < (x j-x l).coeff 0 := by rw [coeff_sub];exact sub_pos.mpr hp
  have hv : Van n (part x V G A) := by
    apply Van.cancel_unit (p:=x j-x l) _ hx.ne'
    rw [hh];exact hi.low.add ho.low
  have hc : 0 < (part x V G A).coeff n*front x V n G := by
    apply pos_of_mul_pos_right _ hx.le
    rw [← mul_assoc,← coeff_low_mul hv,hh,coeff_add,add_mul]
    rcases live_step hl hj hl' hj' with h|h
    · exact add_pos_of_pos_of_nonneg (hi.strict h) ho.weak
    exact add_pos_of_nonneg_of_pos hi.weak (ho.strict h)
  exact ⟨hv,hc.le,fun _ => hc⟩

theorem signed (ht : Tests x V n 1 1) (hβ : edge x V n 1≠0)
    (hmin : ∀ l∈G, ∀ j∉G,value x l<value x j) (A : Finset (Fin m)) :
    Signed x V n G A := by
  refine A.strongDownwardInductionOn ?_ (part_bound A)
  intro A ih _
  by_cases hi : G ⊆ A
  · exact ⟨by rw [part_zero x V hi];exact Van.zero _,
      by rw [part_zero x V hi,coeff_zero,zero_mul],fun h => (h.1 hi).elim⟩
  by_cases ho : Gᶜ ⊆ A
  · exact signed_boundary ht hβ hi ho
  obtain ⟨l,hl,hl'⟩ := not_subset.mp hi
  obtain ⟨j,hj,hj'⟩ := not_subset.mp ho
  exact signed_step hl (mem_compl.mp hj) hl' hj' (hmin l hl j (mem_compl.mp hj))
    (ih (part_bound _) (ssubset_insert hl')) (ih (part_bound _) (ssubset_insert hj'))

end StanleyM3.GeoRows.Group
