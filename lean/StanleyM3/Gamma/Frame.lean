module
public import StanleyM3.Shared.CommonFactor
public import StanleyM3.Pairing.Present
@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

structure Matching (g : Data a m s k l h u) (x y : Fin m → RTree) : Prop where
  left : univ.val.map x = l
  right : univ.val.map y = h
  same : ∀ i, label k (y i) = label k (x i)
  unique : Function.Injective (label k ∘ x)

theorem mates {α β : Type} {L H : Multiset α} {f : α → β} (he : L.map f=H.map f) :
    ∃ t : Multiset (α × α), t.map Prod.fst=L ∧ t.map Prod.snd=H ∧ ∀ z ∈ t, f z.1=f z.2 := by
  induction L using Multiset.induction_on generalizing H with
  | empty =>
    have := congrArg Multiset.card he
    simp only [Multiset.card_map,Multiset.card_zero] at this
    exact ⟨0,by simp, by rw [Multiset.map_zero,Multiset.card_eq_zero.mp this.symm],by simp⟩
  | cons x L ih =>
    obtain ⟨y,hy,e⟩ := Multiset.mem_map.mp (show f x ∈ H.map f by rw [← he];simp)
    obtain ⟨H,rfl⟩ := Multiset.exists_cons_of_mem hy
    rw [Multiset.map_cons,Multiset.map_cons,e,Multiset.cons_inj_right] at he
    obtain ⟨t,ht,ht',h⟩ := ih he
    refine ⟨(x,y) ::ₘ t,by simp [ht],by simp [ht'],fun z hz => ?_⟩
    rcases Multiset.mem_cons.mp hz with rfl|hz
    · exact e.symm
    exact h _ hz

theorem index (g : Data a m s k l h u) : ∃ x y, Matching g x y := by
  obtain ⟨t,hl,hr,ht⟩ := mates g.paired
  have hc : t.toList.length=m := by
    rw [Multiset.length_toList,← Multiset.card_map Prod.fst,hl,g.lenL]
  let z := fun i : Fin m => t.toList.get (Fin.cast hc.symm i)
  have hz : univ.val.map z = t := by
    unfold z
    have aux (m) (h : t.toList.length=m) :
        univ.val.map (fun i : Fin m => t.toList.get (Fin.cast h.symm i)) = t := by
      subst m
      rw [Fin.univ_val_map]
      change (↑(List.ofFn t.toList.get) : Multiset _) = t
      rw [List.ofFn_get,Multiset.coe_toList]
    exact aux m hc
  have he : univ.val.map (Prod.fst ∘ z)=l := by rw [← Multiset.map_map,hz,hl]
  refine ⟨Prod.fst ∘ z,Prod.snd ∘ z,he,by rw [← Multiset.map_map,hz,hr],?_,?_⟩
  · intro i
    exact (ht _ (by rw [← hz];exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ i)))).symm
  have hv := g.simple
  have ha : (univ.val.map (label k ∘ Prod.fst ∘ z)).Nodup := by
    rw [← Multiset.map_map,he];exact hv
  exact fun i j h => Multiset.inj_on_of_nodup_map ha i (mem_val.mpr (mem_univ _))
    j (mem_val.mpr (mem_univ _)) h

namespace Matching
variable (p : Matching g x y)
include p

theorem memL (i : Fin m) : x i ∈ l := by
  rw [← p.left];exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ _))

theorem memR (i : Fin m) : y i ∈ h := by
  rw [← p.right];exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ _))

theorem inL (i : Fin m) : x i ∈ l+h := Multiset.mem_add.mpr (.inl (p.memL i))
theorem inR (i : Fin m) : y i ∈ l+h := Multiset.mem_add.mpr (.inr (p.memR i))

theorem all {t : RTree} (ht : t ∈ l+h) : ∃ i, x i=t ∨ y i=t := by
  rcases Multiset.mem_add.mp ht with ht|ht
  · rw [← p.left] at ht
    obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp ht
    exact ⟨i,.inl hi⟩
  rw [← p.right] at ht
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp ht
  exact ⟨i,.inr hi⟩

theorem off {i j : Fin m} (hn : j ≠ i) : M3.rho (x i) (y j) = k :=
  g.labels_ne (p.memL i) (p.memR j) (by rw [p.same];exact p.unique.ne hn.symm)

theorem step (i : Fin m) : M3.rho (x i) (y i) + (m-1)*k = gap l h u u := by
  have he := g.row_sum (p.memL i)
  rw [← p.right,Multiset.map_map] at he
  change ∑ j, M3.rho (x i) (y j) = _ at he
  rw [← add_sum_erase _ _ (mem_univ i),sum_congr rfl
    (fun j hj => p.off (i:=i) (j:=j) (mem_erase.mp hj).1),
    sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,smul_eq_mul] at he
  rwa [p.right] at he

theorem later (i : Fin m) : k < M3.rho (x i) (y i) := by
  have hh := g.row_min (p.memL i) (p.memR i) g.failure.prefix
  apply hh.lt_of_ne
  intro he
  have hz : (y i).P - (x i).P ≠ 0 :=
    sub_ne_zero.mpr fun e => g.separate (p.memL i) (p.memR i) (P_injective e.symm)
  have hn := (starts hz).2
  change layer _ (M3.rho _ _) ≠ 0 at hn
  rw [← he,Path.layer_sub] at hn
  exact hn (sub_eq_zero.mpr (p.same i))

end Matching

structure Frame (g : Data a m s k l h u) (x y : Fin m → RTree) (q w : ℕ) : Prop
    extends Matching g x y where
  above : k < q
  diag : ∀ i, M3.rho (x i) (y i) = q
  order : q+(m-1)*k=w
  value : gap l h u u=w
  table : Path.Table (l+h) a

theorem frame (g : Data a m s k l h u) (ht : Path.Table (l+h) a) : ∃ x y q w, Frame g x y q w := by
  obtain ⟨x,y,p⟩ := index g
  let i : Fin m := ⟨0,by have := g.three;omega⟩
  exact ⟨x,y,_,_,p,p.later i,fun j => Nat.add_right_cancel ((p.step j).trans (p.step i).symm),
    p.step i,rfl,ht⟩

end StanleyM3.Gamma
