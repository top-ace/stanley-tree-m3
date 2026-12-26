module
public import StanleyM3.Many.Divided

/-! A restricted sum over one residue group.  Reverse the factors
outside the group so the recursion across the gap is additive. -/
@[expose] public section
noncomputable section
namespace StanleyM3.GeoRows.Group
open Polynomial Finset Many
open scoped Classical
variable {m n k : ℕ} {x V Z J : Fin m → T} {G A : Finset (Fin m)} {l j : Fin m} {P : T}


def sign (G : Finset (Fin m)) (j : Fin m) : ℚ := if j ∈ G then 1 else -1

def part (x V : Fin m → T) (G A : Finset (Fin m)) :=
  ∑ i ∈ G,V i * ∏ j ∈ A, C (sign G j)*(x i-x j)

def front (x V : Fin m → T) (n : ℕ) (G : Finset (Fin m)) :=
  (∏ j,sign G j)*edge x V n 1

theorem front_ne (G : Finset (Fin m)) (hβ : edge x V n 1 ≠ 0) : front x V n G≠0 :=
  mul_ne_zero (prod_ne_zero_iff.mpr fun j _ => by unfold sign;split <;> simp) hβ

theorem part_zero (x V : Fin m → T) (h : G ⊆ A) : part x V G A=0 := by
  apply sum_eq_zero
  intro i hi
  rw [prod_eq_zero (h hi) (by rw [sub_self,mul_zero]),mul_zero]

theorem part_full (x V : Fin m → T) (h : Gᶜ ⊆ A) :
    part x V G A=C (∏ j,sign G j)*eraseSum x V A 0 := by
  have he : (∏ j ∈ A,sign G j)=∏ j,sign G j :=
    prod_subset (subset_univ A) fun j _ hj => by
      rw [sign,ite_eq_left (by_contra fun hn => hj (h (mem_compl.mpr hn)))]
  rw [← he,map_prod,eraseSum,mul_sum,part]
  refine Eq.trans (sum_congr rfl ?_) (sum_subset (subset_univ G) ?_)
  · intro i _
    rw [prod_mul_distrib,pow_zero]; ring
  intro i _ hi
  rw [prod_eq_zero (f:=fun j => x i-x j) (h (mem_compl.mpr hi)) (sub_self (x i)),mul_zero,mul_zero]

theorem part_add (x V : Fin m → T) (hl : l∈G) (hj : j∉G) (hl' : l∉A) (hj' : j∉A) :
    (x j-x l)*part x V G A=part x V G (insert l A)+part x V G (insert j A) := by
  rw [part,part,part,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [prod_insert hl',prod_insert hj',sign,sign,ite_eq_left hl,ite_eq_right hj,map_neg,map_one]
  ring

theorem part_mark (hl : l∈G) (hl' : l∉A)
    (hZ : ∀ i ∈ G, Z i-Z l=P*(x i-x l)) (J : Fin m → T) :
    part x (fun i => Z i*J i) G A =
      Z l*part x J G A+P*part x J G (insert l A) := by
  rw [part,part,part,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [prod_insert hl',sign,ite_eq_left hl,map_one]
  linear_combination J i * (∏ j ∈ A, C (sign G j)*(x i-x j)) * hZ i hi

theorem part_empty (x V : Fin m → T) (G : Finset (Fin m)) : part x V G ∅=∑ i ∈ G,V i := by
  simp [part]

theorem part_bound (A : Finset (Fin m)) : A.card ≤ m := by
  simpa using card_le_univ A

theorem part_small (h : ¬G ⊆ A) : A.card < m := by
  obtain ⟨j,_,hj⟩ := not_subset.mp h
  have he := part_bound (insert j A)
  rw [card_insert_of_notMem hj] at he
  exact he

end StanleyM3.GeoRows.Group
