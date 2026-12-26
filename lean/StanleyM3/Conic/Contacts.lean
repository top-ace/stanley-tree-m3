module
public import StanleyM3.Conic.Projection

/-! Compare a generic row of the symmetric product with its
unperturbed nodal term.  No individual contact can drop, since no
contact increases in a generic rational direction. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Conic
open Finset Polynomial Many
open scoped Classical
variable {m n k p q r f N Δ : ℕ} {i j : Fin m}

open Filter
variable {x d y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}


theorem avoid (a b : ℚ) (ha : a≠0) : ∀ᶠ t : ℚ in cofinite, t*a+b≠0 := by
  filter_upwards [eventually_cofinite_ne (-b/a)] with t ht
  exact fun he => ht ((eq_div_iff ha).mpr (eq_neg_of_add_eq_zero_left he))

theorem compare_prod {S : Finset (Fin m)} {D : T} {β : ℚ} {v : Fin m → ℕ}
    (hc : ∀ j∈S,Van (v j) (x j)) (hn : ∀ j∈S,(y j).coeff (v j)≠0)
    (hβ : β≠0) (ht : Term f (D*∏ j∈S,x j) β)
    (hv : Van f (D*∏ j∈S,y j)) : ∀ j∈S,Van (v j) (y j) := by
  let w (j) := (y j).natTrailingDegree
  have hl (j) (_ : j∈S) : Van (w j) (y j) :=
    X_pow_dvd_iff.mpr fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h
  have hw (j) (hj : j∈S) : w j ≤ v j := natTrailingDegree_le_of_ne_zero (hn _ hj)
  have hm := Term.prod (k:=w) (f:=y) (S:=S) (b:=fun j => (y j).coeff (w j))
    (fun j hj => (hl j hj).term)
  have hne : (∏ j∈S,(y j).coeff (w j)) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun j hj => trailingCoeff_ne_zero.mpr ?_
    intro he
    exact hn j hj (by rw [he,coeff_zero])
  have h₀ := hv.mul (Van.prod hc)
  rw [mul_right_comm] at h₀
  have hh := Nat.le_of_add_le_add_left ((ht.mul hm).le (mul_ne_zero hβ hne) h₀)
  intro j hj
  apply (hl j hj).down
  by_contra! h
  exact (not_lt_of_ge hh) (sum_lt_sum hw ⟨j,hj,h⟩)

theorem projective_contact (ht : Projective x y z f n) (hn : 0<n)
    (he : lead x y z f≠0)
    (hx : ∀ i j,i≠j → Van (ρ i j) (x i-x j))
    (hc : ∀ i j,i≠j → (x i-x j).coeff (ρ i j)≠0)
    (h : i≠j) : Van (ρ i j) (y i-z j) := by
  have hh : ∀ᶠ t : ℚ in cofinite, ∀ l∈univ.erase i,
      (Many.factor x y z (C t) 1 i l).coeff (ρ i l) ≠ 0 := by
    apply (eventually_all_finset _).mpr
    intro l hl
    simp only [Many.factor,one_mul,coeff_add,coeff_C_mul]
    exact avoid _ _ (hc i l (mem_erase.mp hl).1.symm)
  obtain ⟨t,hv⟩ := hh.exists
  have hp : Van f (row x y z (C t) 1 i) := by
    rw [row_eq];exact (ht.low ..).opp
  rw [row,← mul_prod_erase _ _ (mem_univ i),
    show Many.factor x y z (C t) 1 i i=delta y z i by simp [Many.factor,delta]] at hp
  have hl := compare_prod (x:=fun l => x i-x l)
    (fun l hl => hx i l (mem_erase.mp hl).1.symm) hv he (ht.one.node hn i) hp j
    (mem_erase.mpr ⟨h.symm,mem_univ _⟩)
  rw [Many.factor,one_mul] at hl
  simpa only [add_sub_cancel_left] using hl.sub ((hx i j h).left (C t))

theorem rational_opposite (hm : 4≤m) (hn : 0<n)
    (hs : ∀ i j,ρ i j=ρ j i) (hvar : ∃ i j,value x i≠value x j)
    (hx : ∀ i j,i≠j → Van (ρ i j) (x i-x j))
    (hc : ∀ i j,i≠j → (x i-x j).coeff (ρ i j)≠0)
    (ht : Bounds x d f n) (he : (moments x d (m-1)).coeff f≠0)
    (hi : (d i).coeff 0≠0) : ∃ j,i≠j ∧ Van (ρ i j+n) (d i+d j) := by
  have hp := projective ht
  have hb : lead x d (-d) f≠0 := (front_value x d f).trans_ne (mul_ne_zero two_ne_zero he)
  have hg : Grid x d (-d) ρ f n :=
    ⟨hp,hm,hn,fun _ => hs _ _,hvar,fun h => hx _ _ h,fun h => hc _ _ h,
      fun h => projective_contact hp hn hb hx hc h,hb⟩
  have hval : value (delta d (-d)) i≠0 := by
    rw [value,delta,Pi.neg_apply,coeff_sub,coeff_neg,sub_neg_eq_add,← two_mul]
    exact mul_ne_zero two_ne_zero hi
  obtain ⟨j,hj,h₁⟩ := hg.opposite hval
  refine ⟨j,hj,Van.nat (l:=2) ?_ (by decide)⟩
  rw [Nat.add_comm (ρ i j)]
  convert h₁ using 1
  simp only [delta,Pi.neg_apply];push_cast;ring

end StanleyM3.Conic
