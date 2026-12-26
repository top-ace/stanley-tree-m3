module
public import StanleyM3.Disjoint.Nodal

/-! Reduction modulo one residue block. Before the first difference,
the two block products agree separately. At the first difference only
the block's own variation survives modulo the root power. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
variable {U : Fin m → V} {a b c : ℚ} {F G : Form} {s t : List Form}
open Polynomial
variable {K : Type} [CommRing K]
variable {f g : Fin m → K[X]} {I : Finset (Fin m)} {N t l : ℕ}
variable {P Q P' Q' : K[X][X]}

theorem group_slice (hp : ∀ j < t, slice (P-P') j = 0)
    (hq : ∀ j < t, slice (Q-Q') j = 0) :
    slice (P*Q-P'*Q') t =
      slice (P-P') t * slice Q 0 + slice (Q-Q') t * slice P' 0 := by
  rw [show P*Q-P'*Q' = (P-P')*Q+(Q-Q')*P' by ring,
    show ∀ A B : K[X][X], slice (A+B) t = slice A t+slice B t from fun _ _ => by
      rw [slice,map_add,coeff_add]; rfl,
    slice_mul hp,slice_mul hq]

theorem group_close [IsDomain K] (hq : (slice Q 0).coeff 0 ≠ 0)
    (hp : slice P' 0 = X^n) (hd : ∀ j, (slice (P-P') j).natDegree < n)
    (he : ∀ j < t, slice (P*Q-P'*Q') j = 0) :
    ∀ j < t, slice (P-P') j = 0 ∧ slice (Q-Q') j = 0 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hh := he _ hj
    rw [group_slice (fun i hi => (ih _ hi (hi.trans hj)).1)
      (fun i hi => (ih _ hi (hi.trans hj)).2),hp] at hh
    have ht : Close n (slice Q 0 * slice (P-P') j) (slice Q 0 * 0) := by
      rw [Close,mul_zero,sub_zero,mul_comm,eq_neg_of_add_eq_zero_left hh,dvd_neg]
      exact dvd_mul_left _ _
    have hz : slice (P-P') j = 0 := by
      have hu := ht.cancel hq
      rw [Close,sub_zero] at hu
      by_contra hn
      have hc := natDegree_le_of_dvd hu hn
      rw [natDegree_X_pow] at hc
      exact (hd _).not_ge hc
    rw [hz,zero_mul,zero_add] at hh
    exact ⟨hz,(mul_eq_zero.mp hh).resolve_right (pow_ne_zero _ X_ne_zero)⟩

theorem group_at [IsDomain K] (hq : (slice Q 0).coeff 0 ≠ 0)
    (hp : slice P' 0 = X^n) (hd : ∀ j, (slice (P-P') j).natDegree < n)
    (he : ∀ j < t, slice (P*Q-P'*Q') j = 0) :
    Close n (slice (P-P') t * slice Q 0) (slice (P*Q-P'*Q') t) := by
  have hh := group_close hq hp hd he
  rw [group_slice (fun j hj => (hh _ hj).1) (fun j hj => (hh _ hj).2),hp]
  exact (Close.plus (dvd_mul_left _ _) _).symm

theorem block_division (f : Fin m → K[X]) (I : Finset (Fin m)) :
    block f I * block f (univ \ I) = block f univ := by
  rw [mul_comm,block,block,block,prod_sdiff (subset_univ _)]

theorem block_reduced [IsDomain K] (h : Positive N f g) (ht : t < N)
    (hd : X^t ∣ row f g i) (hI : 0 < I.card)
    (hg : ∀ j ∈ I, (g j).coeff 0=0)
    (hf : ∀ j ∉ I, (f j).coeff 0 ≠ 0) :
    ∃ H : K[X], Close I.card
      (H * ∏ j ∈ univ \ I, (X-C ((f j).coeff 0))) (C (-(row f g i).coeff t)) := by
  have h₁ : (slice (block f (univ \ I)) 0).coeff 0 ≠ 0 := by
    rw [slice_block,coeff_zero_eq_eval_zero,eval_prod]
    refine prod_ne_zero_iff.mpr fun j hj => ?_
    rw [eval_sub,eval_X,eval_C,zero_sub,neg_ne_zero]
    exact hf _ (mem_sdiff.mp hj).2
  have h₂ : slice (block g I) 0 = X^I.card := by
    rw [slice_block,prod_congr rfl (g := fun _ => X)
      (fun j hj => by rw [hg j hj,map_zero,sub_zero]),prod_const]
  have he : ∀ j<t, slice (block f I * block f (univ \ I) -
      block g I * block g (univ \ I)) j = 0 := by
    intro j hj
    rw [block_division,block_division,slice_positive h i (hj.trans ht),
      X_pow_dvd_iff.mp hd _ hj,neg_zero,map_zero]
  have hh := group_at h₁ h₂ (slice_deg f g hI) he
  rw [block_division,block_division,slice_positive h i ht,slice_block] at hh
  exact ⟨_,hh⟩

end StanleyM3.Disjoint.Plot
