module
public import StanleyM3.Shared.Fibers

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {S : Type} [CommRing S] {ι : Type} {T : Finset ι}

theorem mul_front {P Q : S[X]} (hh : X^n ∣ P) :
    (P*Q).coeff n = P.coeff n * Q.coeff 0 :=
  coeff_edge (X_pow_dvd_iff.mp hh)

theorem at_zero_prod (T : Finset ι) (f : ι → S[X]) :
    (∏ b ∈ T, f b).coeff 0 = ∏ b ∈ T, (f b).coeff 0 := by
  simp only [← constantCoeff_apply,map_prod]

theorem prod_front {P Q : ι → S[X]} {B : ι → S}
    (hp : ∀ b ∈ T, (P b).coeff 0 = B b) (hq : ∀ b ∈ T, (Q b).coeff 0 = B b)
    (h : ∀ b ∈ T, X^n ∣ P b-Q b) :
    X^n ∣ (∏ b ∈ T, P b)-(∏ b ∈ T, Q b) ∧
    ((∏ b ∈ T, P b)-(∏ b ∈ T, Q b)).coeff n =
      ∑ b ∈ T, (P b-Q b).coeff n * ∏ c ∈ T.erase b, B c := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert b T hb ih =>
    have hh := h b (by simp)
    have hp' := fun c (hc : c ∈ T) => hp c (by simp [hc])
    obtain ⟨hd,he⟩ := ih hp' (fun c hc => hq c (by simp [hc])) (fun c hc => h c (by simp [hc]))
    rw [Finset.prod_insert hb,Finset.prod_insert hb,show P b * (∏ b ∈ T, P b) - Q b * (∏ b ∈ T, Q b)
      = (P b-Q b)*(∏ b ∈ T, P b)+((∏ b ∈ T, P b)-(∏ b ∈ T, Q b))*Q b by ring]
    refine ⟨dvd_add (dvd_mul_of_dvd_left hh _) (dvd_mul_of_dvd_left hd _),?_⟩
    rw [coeff_add,mul_front hh,mul_front hd,he,hq b (by simp),
      at_zero_prod,Finset.prod_congr rfl hp',Finset.sum_insert hb,Finset.erase_insert hb,
      Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hn := ne_of_mem_of_not_mem hi hb
    rw [Finset.erase_insert_of_ne hn.symm,Finset.prod_insert
      (show b ∉ T.erase i from fun h => hb (Finset.mem_of_mem_erase h))]
    ring

theorem bundle_zero (φ : Z →+* S) (l : Multiset RTree) :
    (bundle (atom φ) l).coeff 0 = X^l.card := by
  induction l using Multiset.induction_on with
  | empty => simp [bundle]
  | cons x l ih =>
    rw [Multiset.card_cons,pow_succ',← ih]
    unfold bundle
    rw [Multiset.map_cons,Multiset.prod_cons,mul_front (n:=0) (by simp),
      coeff_add,coeff_map,atom_unit,map_one,coeff_C_zero]
    ring

open Polynomial.Bivariate

theorem bundle_lin (A : RTree → S[X]) (l : Multiset RTree) :
    bundle A l = swap (lin (fun x => A x-1) (fun _ => 1) l) := by
  rw [bundle,lin,map_multiset_prod,Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => ?_)
  simp only [Function.comp_def,map_one,mul_one,map_add,swap_C,swap_Y,
    map_sub]
  ring

theorem bundle_small (A : RTree → S[X]) (he : l.card = h.card) (n : ℕ) (hi : l.card ≤ i) :
    ((bundle A l-bundle A h).coeff n).coeff i = 0 := by
  rw [bundle_lin,bundle_lin,coeff_sub,coeff_sub,swap_entry,swap_entry]
  rcases hi.eq_or_lt with hi|hi
  · rw [← hi,lin_one,he,lin_one,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt ((lin_card ..).trans_lt hi),
    coeff_eq_zero_of_natDegree_lt ((lin_card ..).trans_lt (he.symm.trans_lt hi)),
    sub_self]

end StanleyM3.Shared
