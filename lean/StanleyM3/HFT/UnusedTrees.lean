module
public import StanleyM3.HFT.LowerFields
@[expose] public section
open Polynomial

noncomputable section
namespace StanleyM3.HFT.Unused
open RTree
variable {E : Type} [Field E] [CharZero E] {r j n h : ℕ} {π : R →+* E}

def Short (n : ℕ) (x : RTree) := ∀ z ∈ x.children, z.order ≤ n

theorem cut_core {x : RTree} (hx : Short n x) : x.L.map (cut n).toRingHom = x.L := by
  have hp : cut n x.P = x.P := by
    rw [P_eq,map_multiset_prod,Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro y hy
    have e := cut_P y (hx y hy)
    change cut n y.Q = y.Q
    rw [Q_eq,map_add,e,U,cut_complete e (hx y hy)]
  rw [L,← reflect_map,← cut_wt,hp]

theorem cut_tree {x : RTree} (hx : x.order ≤ n) : x.D.map (cut n).toRingHom = x.D := by
  rw [D_eq,Polynomial.map_add,Polynomial.map_C,
    cut_core (fun y hy => (child_lt hy).le.trans hx)]
  change _ + C (cut n x.U) = _
  rw [U,cut_complete (cut_P x hx) hx]

theorem cut_coeff {x : RTree} (hx : Short n x) (i : ℕ) :
    cut n (x.L.coeff i) = x.L.coeff i := by
  have e := congrArg (fun Q : R[X] => Q.coeff i) (cut_core hx)
  rw [coeff_map] at e
  exact e

theorem core_inj {x y : RTree} (h : y.order = x.order) (e : y.L = x.L) : y = x := by
  rw [L,L,h] at e
  have e' := congrArg (reflect x.order) e
  rw [reflect_reflect,reflect_reflect] at e'
  apply P_injective
  rw [← wt_one y.P,← wt_one x.P,e']

theorem core_zero (x : RTree) : x.L.coeff 0 = 0 := by simp [L_eq]

theorem U_range {x : RTree} (hx : x.order = r) :
    x.U = ∑ i ∈ Finset.range r, p (r-i) * x.L.coeff (r-i) := by
  rw [StanleyM3.HFT.Small.U_of_L,hx]

/-- Delete just the highest still unequal index in the completion. -/
theorem split_completion {x y : RTree} (hx : x.order = r) (hy : y.order = r)
    (hsx : Short (h-1) x) (hsy : Short (h-1) y) (hh : 0 < h) (hr : h ≤ r)
    (ht : ∀ i, h < i → y.L.coeff i = x.L.coeff i) :
    y.U - x.U = cut (h-1) (y.U - x.U) + (y.L.coeff h - x.L.coeff h)*p h := by
  rw [← sub_eq_iff_eq_add',U_range hy,U_range hx,← Finset.sum_sub_distrib,map_sum,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem (r-h) (Finset.mem_range.mpr (by omega))]
  · rw [Nat.sub_sub_self hr,map_sub,map_mul,map_mul,cut_coeff hsx,cut_coeff hsy,
      show cut (h-1) (p h) = 0 by simp [cut,p,show ¬ h ≤ h-1 by omega]]
    ring
  · intro i hi ne
    have := Finset.mem_range.mp hi
    by_cases a : h < r-i
    · rw [ht _ a,sub_self,map_zero,sub_zero]
    · rw [map_sub,map_mul,map_mul,cut_coeff hsx,cut_coeff hsy,cut_p (by omega) (by omega),sub_self]

theorem core_coord {x : RTree} (π : R →+* E) (hx : Short n x) :
    (x.L.map (coord π n)).map (algebraMap (lower π n) E) = x.L.map π := by
  ext i
  rw [coeff_map,coeff_map,coeff_map,coord_apply,cut_coeff hx]

theorem core_diff_ne (hi : Independent π r) {x y : RTree} (he : y.order = x.order)
    (hx : Short n x) (hy : Short n y) (hn : n < r) (hne : y ≠ x) :
    (y.D - x.D).map (coord π n) ≠ 0 := by
  intro e
  apply hne
  apply core_inj he
  ext i : 2
  by_cases h0 : i = 0
  · rw [h0,core_zero,core_zero]
  have heq := congrArg (fun P : Polynomial (lower π n) => P.coeff i) e
  simp only [D_eq,coeff_map,coeff_sub,coeff_add,coeff_C,h0,↓reduceIte,
    add_zero,coeff_zero,map_sub,sub_eq_zero] at heq
  have eq := congrArg (algebraMap (lower π n) E) heq
  rw [coord_apply,coord_apply,cut_coeff hx,cut_coeff hy] at eq
  exact hi n hn _ _ (cut_coeff hy i) (cut_coeff hx i) eq


def pair (π : R →+* E) (r h : ℕ) (x y : RTree) :
    Polynomial (lower π (h-1)) × lower π (h-1) :=
  if y.order = r then
    ((y.D-x.D).map (coord π (h-1)),coord π (h-1) (y.L.coeff h-x.L.coeff h))
  else (y.D.map (coord π (h-1)),0)

def Eligible (r h : ℕ) (x y : RTree) : Prop :=
  (y.order = r ∧ y ≠ x ∧ Short (h-1) y ∧ ∀ i, h < i → y.L.coeff i = x.L.coeff i) ∨
  y.order ≤ h-1

theorem pair_good (hi : Independent π r) {x y : RTree} (hx : x.order = r)
    (hsx : Short (h-1) x) (hh : 0 < h) (hr : h ≤ r) (he : Eligible r h x y) :
    Good (min h (r-1)) (pair π r h x y) := by
  rcases he with ⟨hy,hne,hsy,ht⟩|hy
  · simp only [pair,hy,↓reduceIte,Good]
    refine ⟨core_diff_ne hi (hy.trans hx.symm) hsx hsy (by omega) hne,?_⟩
    rcases hr.eq_or_lt with e|e
    · left
      have ey : y.L.coeff h = 1 := by rw [e,← hy,← L_degree y]; exact y.L_monic.coeff_natDegree
      have ex : x.L.coeff h = 1 := by rw [e,← hx,← L_degree x]; exact x.L_monic.coeff_natDegree
      rw [ey,ex,sub_self,map_zero]
    · right
      rw [min_eq_left (by omega)]
      constructor
      · apply natDegree_map_le.trans
        apply natDegree_le_iff_coeff_eq_zero.mpr
        intro i hlt
        have hn : i ≠ 0 := by omega
        simp only [D_eq,coeff_sub,coeff_add,coeff_C,hn,↓reduceIte,ht i hlt,sub_self]
      · simp only [coeff_map,coeff_sub,D_eq,coeff_add,coeff_C,hh.ne',↓reduceIte,add_zero]
  · have hne : y.order ≠ r := by omega
    simp only [pair,hne,↓reduceIte,Good]
    exact ⟨(y.D_monic.map _).ne_zero,Or.inl trivial⟩

theorem pair_eval (π : R →+* E) {x y : RTree} (hx : x.order = r)
    (hsx : Short (h-1) x) (hh : 0 < h) (hr : h ≤ r) (he : Eligible r h x y) :
    partner (π (p h)) (pair π r h x y) =
      if y.order = r then y.D.map π - x.D.map π else y.D.map π := by
  rcases he with ⟨hy,_,hsy,ht⟩|hy
  · simp only [pair,hy,↓reduceIte,partner]
    rw [D_eq,D_eq,add_sub_add_comm,Polynomial.map_add,← map_sub,Polynomial.map_C,
      Polynomial.map_sub,Polynomial.map_add,Polynomial.map_sub,core_coord π hsy,core_coord π hsx,Polynomial.map_C,
      coord_apply,coord_apply,map_sub (cut _) (y.L.coeff h),cut_coeff hsx,cut_coeff hsy]
    rw [Polynomial.map_add,Polynomial.map_add,Polynomial.map_C,Polynomial.map_C,
      add_sub_add_comm,add_assoc,← map_add,← map_mul π,← map_add π,
      ← split_completion hx hy hsx hsy hh hr ht,map_sub π,map_sub]
  · have hne : y.order ≠ r := by omega
    simp only [pair,hne,↓reduceIte,partner,map_zero,zero_mul,add_zero]
    ext i
    rw [coeff_map,coeff_map,coeff_map,coord_apply]
    have e := congrArg (fun Q : R[X] => Q.coeff i) (cut_tree hy)
    rw [coeff_map] at e
    exact congrArg π e


theorem pair_product {x : RTree} (hx : x.order = r) (hsx : Short (h-1) x)
    (hh : 0 < h) (hr : h ≤ r) (s : Multiset RTree) (hs : ∀ y ∈ s, Eligible r h x y)
    (hd : x.D.map π ∣ (s.map D).prod.map π) :
    x.D.map π ∣ ((s.map (pair π r h x)).map (partner (π (p h)))).prod := by
  let φ := Ideal.Quotient.mk (Ideal.span ({x.D.map π} : Set E[X]))
  have he (a : E[X]) : φ a = 0 ↔ x.D.map π ∣ a :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  rw [← he]
  rw [← he,Polynomial.map_multiset_prod] at hd
  rw [← hd,_root_.map_multiset_prod,_root_.map_multiset_prod]
  simp only [Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro y hy
  simp only [Function.comp_apply,pair_eval π hx hsx hh hr (hs y hy)]
  split
  · rw [map_sub,(he _).mpr (dvd_refl _),sub_zero]
  · rfl

theorem tree_step [IsAlgClosed E] (hi : Independent π r) (hr2 : 1 < r)
    {x : RTree} (hx : x.order = r) (hsx : Short (h-1) x)
    (hh : 0 < h) (hr : h ≤ r) (s : Multiset RTree) (hs : ∀ y ∈ s, Eligible r h x y)
    (hd : x.D.map π ∣ (s.map D).prod.map π) :
    IsAlgebraic (lower π (h-1)) (π x.U) := by
  have hc : (x.L.map (coord π (h-1))).natDegree = r := by
    rw [x.L_monic.natDegree_map,L_degree,hx]
  refine step (x.L_monic.map (coord π (h-1))) (show 0 < min h (r-1) by omega)
    (by omega) (π (p h)) (π x.U) (s.map (pair π r h x)) ?_ ?_
  · intro a ha
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp ha
    exact pair_good hi hx hsx hh hr (hs y hy)
  · rw [core_coord π hsx,← Polynomial.map_C,← Polynomial.map_add,← D_eq]
    exact pair_product hx hsx hh hr s hs hd

end StanleyM3.HFT.Unused
