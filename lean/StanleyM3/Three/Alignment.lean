module
public import StanleyM3.Three.Kernel

/-! Matching by any common column, retaining repeated occurrences.
For residue columns the three signed power sums yield the matching. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {S : Type} {f : RTree → S}

theorem align_pairs (he : l.map f = h.map f) :
    ∃ t : Multiset (RTree × RTree), t.map Prod.fst = l ∧ t.map Prod.snd = h ∧
      ∀ z ∈ t, f z.1 = f z.2 := by
  rw [← Multiset.rel_eq,Multiset.rel_map] at he
  induction he with
  | zero => exact ⟨0,rfl,rfl,by simp⟩
  | @cons x y s t hxy _ ih =>
    obtain ⟨u,hu,hv,hh⟩ := ih
    refine ⟨(x,y) ::ₘ u,by rw [Multiset.map_cons,hu],by rw [Multiset.map_cons,hv],?_⟩
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl|hz
    · exact hxy
    exact hh z hz

theorem aligned (hl : l.card = m) (he : l.map f = h.map f) :
    ∃ D : Deck m l h, ∀ i, f (D.left i) = f (D.right i) := by
  obtain ⟨t,h₁,h₂,ht⟩ := align_pairs he
  have hc : t.toList.length = m := by
    rw [Multiset.length_toList,← Multiset.card_map Prod.fst,h₁,hl]
  clear hl
  subst m
  let g := t.toList.get
  have hg : univ.val.map g = t := by rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]
  refine ⟨⟨Prod.fst ∘ g,Prod.snd ∘ g,by rw [← Multiset.map_map,hg,h₁],
    by rw [← Multiset.map_map,hg,h₂]⟩,fun i => ?_⟩
  exact ht (g i) (by rw [← hg];exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ i)))

theorem aligned_unique (D : Deck m l h) (hn : (l.map f).Nodup) :
    Function.Injective (f ∘ D.left) := by
  rw [← D.listL,Multiset.map_map] at hn
  exact fun i j he => Multiset.inj_on_of_nodup_map hn i (mem_val.mpr (mem_univ i))
    j (mem_val.mpr (mem_univ j)) he

theorem bracket_three [CommRing S] (D : Deck 3 l h) (f : RTree → S) :
    bracket l h f = (f (D.left 0)-f (D.right 0)) + (f (D.left 1)-f (D.right 1)) +
      (f (D.left 2)-f (D.right 2)) := by
  rw [bracket,list_sum D.listL,list_sum D.listR,Fin.sum_univ_three,Fin.sum_univ_three]
  abel

theorem all_powers {g : RTree → R} (D : Deck m l h)
    (he : ∀ j ≤ m, bracket l h (fun z => g z ^ j) = 0) : l.map g = h.map g := by
  have hs (j : ℕ) (hj : j ≤ m) : sel g l j = sel g h j := by
    have hv := Moments.elem_of_power (x := fun i => g (D.left i)) (y := fun i => g (D.right i))
      (k := j) (fun r hr => by
        have hh := he r (hr.trans hj)
        rw [bracket,list_sum D.listL,list_sum D.listR,sub_eq_zero] at hh
        exact hh)
    exact (elem_sel (RingHom.id R) D.listL g hj).symm.trans
      (hv.trans (elem_sel (RingHom.id R) D.listR g hj))
  have hl : l.card = m := by rw [← D.listL,Multiset.card_map,card_val,card_univ,Fintype.card_fin]
  have hh : h.card = m := by rw [← D.listR,Multiset.card_map,card_val,card_univ,Fintype.card_fin]
  have hp : linProd g (fun _ => 1) l = linProd g (fun _ => 1) h := by
    ext i
    by_cases hi : i ≤ m
    · rw [lin_sel _ _ (hi.trans_eq hl.symm),lin_sel _ _ (hi.trans_eq hh.symm),
        hl,hh,hs _ (by omega)]
    rw [coeff_eq_zero_of_natDegree_lt ((lin_degree ..).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt ((lin_degree ..).trans_lt (by omega))]
  have ht := congrArg Polynomial.roots hp
  rw [lin_roots,lin_roots] at ht
  exact Multiset.map_injective neg_injective ht

end StanleyM3.Three

