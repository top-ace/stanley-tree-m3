module
public import StanleyM3.Shared.TwoMarks

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {S : Type} {f : RTree → S} {T : Finset S} {b₀ : S}

def group (f : RTree → S) (l : Multiset RTree) (b : S) : Multiset RTree :=
  l.filter (fun y => f y = b)

def nodes (f : RTree → S) (l : Multiset RTree) := (l.map f).toFinset

theorem group_card (f : RTree → S) (l : Multiset RTree) (b : S) :
    (group f l b).card = (l.map f).count b := by
  rw [Multiset.count_eq_card_filter_eq,Multiset.filter_map,Multiset.card_map]
  congr 1
  apply filter_eq
  intro _ _;exact eq_comm

theorem group_mem {b : S} : x ∈ group f l b ↔ x ∈ l ∧ f x=b :=
  Multiset.mem_filter

theorem nodes_mem {b : S} : b ∈ nodes f l ↔ ∃ x ∈ l, f x=b :=
  Multiset.mem_toFinset.trans Multiset.mem_map

theorem group_pos {b : S} (hb : b ∈ nodes f l) : 0 < (group f l b).card := by
  rw [group_card]
  exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hb)

theorem collect (hf : ∀ x ∈ l, f x ∈ T) :
    ∑ b ∈ T, group f l b = l := by
  induction l using Multiset.induction_on with
  | empty => simp [group]
  | cons x l ih =>
    have he (b) : group f (x ::ₘ l) b = (if b=f x then {x} else 0) + group f l b := by
      simp [group,Multiset.filter_cons,eq_comm]
    rw [Finset.sum_congr rfl (fun b _ => he b),Finset.sum_add_distrib,Finset.sum_ite_eq',
      ite_eq_left (hf x (by simp)),ih (fun y hy => hf y (by simp [hy]))]
    simp

theorem size_sum (f : RTree → S) (l : Multiset RTree) :
    ∑ b ∈ nodes f l, (group f l b).card = l.card := by
  have hv : ∀ x ∈ l, f x ∈ nodes f l := fun x hx => nodes_mem.mpr ⟨_,hx,rfl⟩
  simpa using congrArg Multiset.card (collect hv)

variable [CommRing S]

def bundle (A : RTree → S[X]) (l : Multiset RTree) : S[X][X] :=
  (l.map fun x => (A x).map C + C (X-1)).prod

def line (b : S) : S[X][X] := 1 + C X + X*C (C b)
def along (b : S) : S[X] →+* S[X][X] := eval₂RingHom (C.comp C) (line b)

theorem along_X (b : S) : along b X = line b := eval₂_X _ _

theorem along_C (b t : S) : along b (C t) = C (C t) :=
  eval₂_C _ _

theorem map_bundle (A : RTree → S[X]) (he : ∀ x ∈ l, f x=b₀) :
    (bundle A l).map (along b₀) = sheet A f l := by
  rw [bundle,Polynomial.map_multiset_prod,Multiset.map_map,sheet]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro x hx
  change ((A x).map C + C (X-1)).map (along b₀) = _
  rw [Polynomial.map_add,Polynomial.map_map,Polynomial.map_C,
    map_sub,along_X,map_one,show (along b₀).comp C = C.comp C from RingHom.ext (along_C b₀),
    he x hx,line,add_sub_assoc,add_comm (1:_)]
  simp [map_add]

theorem sheet_sum (A : RTree → S[X]) (f : RTree → S) (T : Finset S) (g : S → Multiset RTree) :
    sheet A f (∑ b ∈ T, g b) = ∏ b ∈ T, sheet A f (g b) := by
  induction T using Finset.induction_on with
  | empty => simp [sheet]
  | @insert b T hb ih =>
    rw [Finset.sum_insert hb,Finset.prod_insert hb,← ih]
    simp [sheet]

theorem sheet_groups (A : RTree → S[X]) (hf : ∀ x ∈ l, f x ∈ T) :
    sheet A f l = ∏ b ∈ T, (bundle A (group f l b)).map (along b) := by
  conv_lhs => rw [← collect hf]
  rw [sheet_sum]
  exact Finset.prod_congr rfl fun b _ => (map_bundle _ fun _ hx => (group_mem.mp hx).2).symm

end StanleyM3.Shared
