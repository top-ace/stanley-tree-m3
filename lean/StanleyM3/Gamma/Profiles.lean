module
public import StanleyM3.Gamma.UpperSpan

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open HFT.Profiles (K vector)

theorem line_of_minors {L ι : Type} [Field L] {x y z : ι → L}
    (h : ∀ i j, (y i-x i)*(z j-x j) = (z i-x i)*(y j-x j)) :
    Collinear L ({x,y,z} : Set (ι → L)) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases he : y=x
  · subst y
    refine ⟨x,z-x,?_⟩
    intro w hw
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    rcases hw with rfl|rfl|rfl
    · exact ⟨0,by simp⟩
    · exact ⟨0,by simp⟩
    exact ⟨1,by simp [vadd_eq_add]⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  refine ⟨x,y-x,?_⟩
  intro w hw
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
  rcases hw with rfl|rfl|rfl
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp [vadd_eq_add]⟩
  refine ⟨(w i-x i)/(y i-x i),?_⟩
  ext j
  simp only [vadd_eq_add,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  field_simp [sub_ne_zero.mpr hi]
  linear_combination h i j

theorem profile_rigid {t : Fin m → Fr} (hm : 3 ≤ m) (ht : Function.Injective t)
    (ho : ∀ i, (x i).order=d) (ha : ∀ n < d, Span t 1 (fun i => entry n (x i).P)) :
    ∀ i j, x i=x j := by
  by_contra! h
  obtain ⟨i,j,hij⟩ := h
  have hx : Function.Injective x := by
    intro p q he
    by_contra hn
    apply hij
    apply P_injective
    apply Agree.eq_of_bound _ ((x i).P_degree.trans_eq (ho i))
      ((x j).P_degree.trans_eq (ho j))
    intro n hd
    obtain ⟨A,B,hB⟩ := (ha n hd).affine
    have hv := hB p
    rw [he,hB q,add_right_inj] at hv
    have hz : B=0 := by
      by_contra hb
      exact hn (ht (mul_left_cancel₀ hb hv.symm))
    apply emb_injective
    change entry n (x i).P=entry n (x j).P
    rw [hB,hB,hz,zero_mul,zero_mul]
  have hm' : (univ.erase i |>.erase j).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem (mem_erase.mpr ⟨hx.ne_iff.mp hij.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ i),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨r,hr⟩ := hm'
  obtain ⟨h₁,h₂⟩ := mem_erase.mp hr
  apply (HFT.noncol hij (hx.ne (mem_erase.mp h₂).1.symm) (hx.ne h₁.symm)
    (ho i) (ho j) (ho r)).1
  apply line_of_minors
  intro a b
  apply (K d).subtype.injective
  have he (t : Fin m) (a : Set.Ico 1 d) :
      (K d).subtype (vector false d (x t) (ho t) a) = entry a (x t).P :=
    HFT.Profiles.component false (ho t) a
  simp only [map_mul,map_sub,he]
  obtain ⟨A,B,ha'⟩ := (ha a a.property.2).affine
  obtain ⟨C,D,hb'⟩ := (ha b b.property.2).affine
  change (entry a (x j).P-entry a (x i).P)*(entry b (x r).P-entry b (x i).P) =
    (entry a (x r).P-entry a (x i).P)*(entry b (x j).P-entry b (x i).P)
  simp only [ha',hb']
  ring

end StanleyM3.Gamma
