module
public import StanleyM3.Polygon.Circle
public import StanleyM3.Disjoint.Align

/-! The completed direction list as a genuine multiset of unoriented
lines. The diagonal slot is the direction adjoined at each vertex. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Polygon
open StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m : ℕ} {K : Type} [Field K]
variable {P T : Fin m → K × K} {A U : Fin m → V}
variable {D : Fin m → Fin m → V} {i j : Fin m} {d e : V}

def slots (P T : Fin m → K × K) (i j : Fin m) :=
  if i=j then T i else P j-P i

@[simp] theorem slots_self (P T : Fin m → K × K) (i : Fin m) : slots P T i i = T i :=
  ite_eq_left rfl

theorem slots_off (T : Fin m → K × K) (h : i ≠ j) :
    slots P T i j = P j-P i := ite_eq_right h

def direction (d : K × K) : Set (K × K) := {z | area d z = 0}

def listAt (P T : Fin m → K × K) (i : Fin m) :=
  univ.val.map (direction ∘ slots P T i)

theorem listAt_eq (P T : Fin m → K × K) (i : Fin m) :
    listAt P T i =
      direction (T i) ::ₘ (univ.erase i).val.map (fun j => direction (P j-P i)) := by
  have h : univ.val = i ::ₘ (univ.erase i).val :=
    by rw [Finset.erase_val,Multiset.cons_erase (mem_val.mpr (mem_univ _))]
  rw [listAt,h,Multiset.map_cons,Function.comp_apply,slots_self]
  congr 1
  refine Multiset.map_congr rfl ?_
  intro j hj
  rw [Function.comp_apply,slots_off T (mem_erase.mp (mem_val.mp hj)).1.symm]

def Spans (P : Fin m → K × K) : Prop :=
  ∃ i j k, area (P j-P i) (P k-P i) ≠ 0

structure Filled (P T : Fin m → K × K) : Prop where
  size : 4 ≤ m
  inj : Function.Injective P
  wide : Spans P
  nz : ∀ i, T i ≠ 0
  same : ∀ i j, ∃ p : Equiv.Perm (Fin m),
    ∀ k, area (slots P T i k) (slots P T j (p k)) = 0

theorem fill (hm : 4 ≤ m) (hi : Function.Injective P) (hw : Spans P)
    (ht : ∀ i, T i ≠ 0) (h : ∀ i j, listAt P T i = listAt P T j) :
    Filled P T := by
  refine ⟨hm,hi,hw,ht,?_⟩
  intro i j
  obtain ⟨p,hp⟩ := perm_of_lists (h i j)
  refine ⟨p,fun k => ?_⟩
  change slots P T j (p k) ∈ direction (slots P T i k)
  have hh : direction (slots P T j (p k)) = direction (slots P T i k) := congrFun hp k
  rw [← hh]
  change area _ _ = 0
  rw [area,mul_comm,sub_self]

theorem Filled.slot_ne (h : Filled P T) (i j : Fin m) : slots P T i j ≠ 0 := by
  by_cases he : i=j
  · rw [he,slots_self]; exact h.nz j
  rw [slots_off _ he]
  exact sub_ne_zero.mpr (h.inj.ne (Ne.symm he))

theorem Spans.wide (h : Spans A) : Wide A A := by
  obtain ⟨i,j,k,h⟩ := h
  intro d hd c h₁ _
  exact h (trans hd (by rw [det_sub,h₁,h₁,sub_self]) (by rw [det_sub,h₁,h₁,sub_self]))

theorem count_equiv {F G : Fin m → V} (p : Equiv.Perm (Fin m))
    (h : ∀ i, det d (F i) = 0 ↔ det d (G (p i)) = 0) : count d F = count d G := by
  unfold count
  rw [← card_map (f := p.toEmbedding)]
  congr 1
  ext k
  obtain ⟨i,rfl⟩ := p.surjective k
  rw [mem_filter,mem_map]
  constructor
  · rintro ⟨j,hj,he⟩
    have hi : j=i := p.injective he
    exact ⟨mem_univ _,(h i).mp (hi ▸ (mem_filter.mp hj).2)⟩
  intro hk
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,(h i).mpr hk.2⟩,rfl⟩

theorem deck (h : Filled A U) : Deck A A (slots A U) := by
  have hr (d) (i j) : count d (slots A U i) = count d (slots A U j) := by
    obtain ⟨p,hp⟩ := h.same i j
    exact count_equiv p (fun k => det_flip.trans
      ((det_eq (h.slot_ne _ _) (h.slot_ne _ _) (hp k) d).trans det_flip))
  refine ⟨h.size,h.wide.wide,h.slot_ne,?_,fun d _ => hr d,?_⟩
  · intro i j hij
    exact slots_off _ (ne_of_apply_ne _ hij)
  intro d _ i j
  rw [hr d i j]
  apply count_equiv (Equiv.refl _)
  intro k
  by_cases he : j=k
  · subst k; rfl
  change det d (slots A U j k) = 0 ↔ det d (slots A U k j) = 0
  rw [slots_off _ he,slots_off _ (Ne.symm he),← neg_sub (A k) (A j),det_neg,neg_eq_zero]

/-- Rescaling the adjoined directions does not change any incidence. -/
def Parallel (T U : Fin m → V) := ∀ i, ∃ a : ℚ, a≠0 ∧ U i = a • T i

variable {W : Fin m → V}

theorem Parallel.slot (h : Parallel U W) (A : Fin m → V) (i j : Fin m) :
    ∃ a : ℚ, a ≠ 0 ∧ slots A W i j = a • slots A U i j := by
  by_cases he : i=j
  · subst j; simp only [slots_self]; exact h i
  exact ⟨1,one_ne_zero,by rw [slots_off _ he,slots_off _ he,one_smul]⟩

theorem Parallel.pairs (h : Parallel U W) (A : Fin m → V) (i j k l : Fin m) :
    area (slots A W i j) (slots A W k l) = 0 ↔ area (slots A U i j) (slots A U k l) = 0 := by
  obtain ⟨a,ha,ha'⟩ := h.slot A i j
  obtain ⟨b,hb,hb'⟩ := h.slot A k l
  change det _ _ = 0 ↔ det _ _ = 0
  rw [ha',hb',scale_det,det_scale,mul_eq_zero,mul_eq_zero,
    or_iff_right ha,or_iff_right hb]

theorem Filled.reweight (h : Filled A U) (hp : Parallel U W) : Filled A W := by
  refine ⟨h.size,h.inj,h.wide,?_,?_⟩
  · intro i
    obtain ⟨a,ha,he⟩ := hp i
    rw [he]; exact smul_ne_zero ha (h.nz i)
  intro i j
  obtain ⟨p,hp'⟩ := h.same i j
  exact ⟨p,fun k => (hp.pairs ..).mpr (hp' k)⟩

theorem Filled.config (h : Filled A U) (hp : Parallel U W) (hj : Jet A A W) :
    Config A A (slots A W) 0 := by
  have hd := deck (h.reweight hp)
  refine ⟨hd,matched_clean hd h.inj,fun i => ?_,fun _ _ hij => h.inj.ne hij,?_⟩
  · rw [zero_smul,add_zero]
  simpa only [slots_self] using hj

end StanleyM3.Polygon
