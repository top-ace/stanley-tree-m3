module
public import StanleyM3.Disjoint.Jet

/-! In the disjoint case a repeated direction gives fewer than m
levels in the perpendicular projection. The first moment restricted
to an extreme level then determines the unique point on that level. -/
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

def levels (A : Fin m → V) (d : V) := univ.image (fun i => det d (A i))

def window (d : V) (H : Finset ℚ) : List Form := H.toList.map (fun k => ⟨d,-k⟩)

theorem window_eval (d : V) (H : Finset ℚ) (x : V) :
    out (window d H) x = ∏ k ∈ H, (det d x-k) := by
  rw [out,window,List.map_map,Finset.prod_map_toList]
  simp [val,Function.comp_def,sub_eq_add_neg]

theorem window_one (hA : ∀ i, det d (A i) = c → A i=x) :
    ∀ i, out (along d::window d ((levels A d).erase c)) (A i) =
      dot d x * out (window d ((levels A d).erase c)) (A i) := by
  intro i
  rw [out_cons,val_along]
  by_cases hc : det d (A i) = c
  · rw [hA i hc]
  rw [window_eval,prod_eq_zero (mem_erase.mpr ⟨hc,show det d (A i) ∈ levels A d from mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩)
    (sub_self _),mul_zero,mul_zero]

theorem window_ne (hc : c ∈ levels A d) :
    ∑ i, out (window d ((levels A d).erase c)) (A i) ≠ 0 := by
  let t := univ.filter (fun i => det d (A i)=c)
  let W := window d ((levels A d).erase c)
  obtain ⟨i,_,hi⟩ := mem_image.mp hc
  have he : ∑ j, out W (A j) = ∑ j ∈ t, out W (A j) := by
    symm
    refine sum_subset (filter_subset _ _) fun j hj hn => ?_
    have he : det d (A j) ≠ c := fun e => hn (mem_filter.mpr ⟨hj,e⟩)
    rw [show W = _ from rfl,window_eval,
      prod_eq_zero (mem_erase.mpr ⟨he,show det d (A j) ∈ levels A d from mem_image.mpr ⟨j,hj,rfl⟩⟩) (sub_self _)]
  have hh : 0 < t.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  rw [he,sum_congr rfl (g := fun _ => ∏ k ∈ (levels A d).erase c, (c-k))
    (fun j hj => by rw [show W = _ from rfl,window_eval,(mem_filter.mp hj).2]),sum_const,nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hh.ne') (prod_ne_zero_iff.mpr fun k hk =>
    sub_ne_zero.mpr (mem_erase.mp hk).1.symm)

namespace Deck
variable (g : Deck A B D)
include g

theorem fibers (hd : d ≠ 0) (hc : incidence d D) :
    levels A d = levels B d := by
  obtain ⟨i,j,hij⟩ := hc
  have he := count_pos hij
  ext b
  constructor
  · intro hb
    obtain ⟨k,_,rfl⟩ := mem_image.mp hb
    rw [g.rows d hd i k] at he
    obtain ⟨z,hz⟩ := count_exists he
    exact mem_image.mpr ⟨z,mem_univ _,(g.movement hd hz).symm⟩
  intro hb
  obtain ⟨k,_,rfl⟩ := mem_image.mp hb
  rw [g.cols d hd i k] at he
  obtain ⟨z,hz⟩ := count_exists he
  exact mem_image.mpr ⟨z,mem_univ _,g.movement hd hz⟩

theorem separated_clean (hs : Separate A B) (hj : Jet A B U)
    (gap : ∀ i, B i=A i+a • U i) : Clean D := by
  intro i j k hjk hh
  let d := D i j
  have hd : d ≠ 0 := g.nz i j
  have hc : incidence d D := ⟨i,j,det_self _⟩
  have hd' := g.fibers hd hc
  have hn : (levels B d).card < m := by
    have hi : ¬Set.InjOn (fun z => det d (B z)) (↑(univ : Finset (Fin m)) : Set (Fin m)) := by
      intro hi
      exact hjk (hi (mem_univ _) (mem_univ _)
        ((g.movement hd (i:=i) (j:=j) (det_self _)).symm.trans (g.movement hd hh)))
    have hh := card_image_le (s := (univ : Finset (Fin m))) (f := fun z => det d (B z))
    exact (hh.lt_of_ne (fun he => hi (card_image_iff.mp he))).trans_eq (by simp)
  obtain ⟨r,_,hr⟩ := exists_min_image univ (fun i => det d (A i)) ⟨i,mem_univ _⟩
  let c := det d (A r)
  have hA : c ∈ levels A d := mem_image.mpr ⟨r,mem_univ _,rfl⟩
  have hB : c ∈ levels B d := hd' ▸ hA
  obtain ⟨s,_,hs'⟩ := mem_image.mp hB
  have hlow (z) : c ≤ det d (B z) := by
    have hz : det d (B z) ∈ levels A d := hd'.symm ▸ mem_image.mpr ⟨z,mem_univ _,rfl⟩
    obtain ⟨l,_,hl⟩ := mem_image.mp hz
    rw [← hl]; exact hr _ (mem_univ _)
  have h₁ (t) (ht : det d (A t) = c) : A t = A r :=
    (g.lowest hd hc (fun u v _ => g.node _ _ (hs u v)) hlow ht.symm).symm
  have h₂ (t) (ht : det d (B t) = c) : B t = B s :=
    (g.swap.lowest hd ⟨j,i,by simp [rev,d]⟩
      (fun u v _ => g.swap.node _ _ (hs v u).symm)
      (fun z => hs'.trans_le (hr z (mem_univ _))) (hs'.trans ht.symm)).symm
  let H := window d ((levels A d).erase c)
  have hlen : H.length+1 < m := by
    unfold H window
    rw [List.length_map,length_toList,card_erase_add_one hA,hd']
    exact hn
  have h₁' := window_one h₁
  have h₂' := window_one h₂
  rw [← hd'] at h₂'
  have ht := hj.values gap (t := along d::H) (by rwa [List.length_cons])
  have hu := hj.values gap (t := H) (by omega)
  have hne := window_ne hA
  unfold H at ht hu
  simp_rw [h₁',h₂',← mul_sum] at ht
  rw [hu] at ht hne
  exact hs _ _ (axes hd hs'.symm (mul_right_cancel₀ hne ht))

end Deck
end StanleyM3.Disjoint.Plot
