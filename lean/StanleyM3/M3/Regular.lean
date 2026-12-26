module
public import StanleyM3.M3.Squares

@[expose] public section
noncomputable section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_X_of_ne)
variable {z : RTree}

theorem slope_tail (hx : x.order = a) (hr : r < a) : pderiv r (tailQ x) = slope r x := by
  rw [tailQ,map_sub,p,hx,pderiv_X_of_ne hr.ne',sub_zero]; rfl

def Regular (r : ℕ) (l h : Multiset RTree) :=
  ∀ x ∈ l, ∀ y ∈ h, Agree (rho x y) (slope r y) (slope r x)

theorem Prepared.regular (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hr : r < a) (hc : Clear r u v) (he : u ≠ v) (hs : r ≤ s ∨ 4 ≤ m) :
    Regular r l h := by
  intro x hx y hy
  have hh : a < 2*r := by have := (q.room hp.layers).2; omega
  have hflat := hp.regular_product q hr hc he hs hx
  have hz (z) (hz : z ∈ h) :
      pderiv r (pderiv r (tailQ z-tailQ x)) = 0 := by
    rw [map_sub,slope_tail (q.right z hz) hr,slope_tail (q.left x hx) hr,map_sub,
      slope_const (q.right z hz) hh,slope_const (q.left x hx) hh,sub_self]
  have hρ (z) (hz : z ∈ h) := rho_start (q.left x hx) (q.right z hz) (q.separate hx hz)
  have hf := hρ y hy
  obtain ⟨w,ew⟩ := Multiset.exists_cons_of_mem hy
  have sub (z) (hz : z ∈ w) : z ∈ h := by rw [ew]; exact Multiset.mem_cons_of_mem hz
  have hg := starts_prod (s:=w) (f:=fun z => tailQ z-tailQ x) (n:=rho x)
    (fun z hz => hρ z (sub _ hz))
  have hh' := curvature (s:=w) (r:=r) (f:=fun z => tailQ z-tailQ x)
    (fun z h => hz z (sub _ h))
  rw [← q.row_sum hx,ew,Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,
    Multiset.prod_cons] at hflat
  have e := regular_factor hf hg (hz y hy) hh' hflat
  rwa [map_sub,slope_tail (q.right y hy) hr,slope_tail (q.left x hx) hr,agree_sub] at e

theorem slope_low (hx : x.order = a) (hy : y.order = a) (hr : r < a) (hr' : 0 < r)
    (h : Agree (a-r) (slope r y) (slope r x)) :
    slope r y - slope r x = layer (y.P-x.P) (a-r) := by
  have e (z : RTree) (hz : z.order = a) :
      slope r z = layer z.P (a-r) + pderiv r z.P + complete (a-r) (pderiv r z.P) := by
    have hh := Connected.pderiv_Q z (j:=z.order-r) (by omega)
    rw [hz,Nat.sub_sub_self hr.le] at hh;exact hh
  have h₁ : Agree (a-r) (pderiv r y.P) (pderiv r x.P) := by
    intro i hi
    have eq (z : RTree) (hz : z.order = a) : layer (slope r z) i = layer (pderiv r z.P) i := by
      rw [e z hz,Connected.layer_add,Connected.layer_add,layer_pure_zero (layer_pure _ _) hi.ne,
        layer_pure_zero (complete_pure _ _) hi.ne,zero_add,add_zero]
    rw [← eq y hy,← eq x hx,h i hi]
  have h₂ := h₁.eq_of_bound (show (wt (pderiv r y.P)).natDegree < a-r by
    have := pd_bound (Nat.le_sub_one_of_lt (y.P_degree.trans_eq hy)) r;omega)
    (show (wt (pderiv r x.P)).natDegree < a-r by
    have := pd_bound (Nat.le_sub_one_of_lt (x.P_degree.trans_eq hx)) r;omega)
  rw [e y hy,e x hx,h₂,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  simp [layer]


theorem Pair.row_min (q : Pair a m s l h u v) (hx : x ∈ l) (hy : y ∈ h) (hl : Layers (l+h) d) :
    d ≤ rho x y :=
  (agree_sub.mpr (hl.cross hx hy).symm).le_first (sub_ne_zero.mpr (fun he =>
    q.separate hx hy (P_injective he.symm)))

theorem Regular.diff (hr : r < a) (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hreg : Regular r l h) (hx : x ∈ l) (hy : y ∈ h) :
    slope r y - slope r x = layer (y.P-x.P) (a-r) := by
  have := (q.room hp.layers).2
  exact slope_low (q.left x hx) (q.right y hy) hr (by omega)
    ((hreg x hx y hy).mono (q.row_min hx hy hp.layers))

theorem Regular.tangent (hr : r < a) (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hreg : Regular r l h) (hx : x ∈ l) (hy : y ∈ h) :
    Tangent r (rho x y) (if rho x y = a-r then 1 else 0) (tailQ y-tailQ x) := by
  have hh := q.separate hx hy
  have hs := rho_start (q.left _ hx) (q.right _ hy) hh
  have hm := q.row_min hx hy hp.layers
  have hv := starts (sub_ne_zero.mpr (show y.P ≠ x.P from fun e => hh (P_injective e.symm)))
  refine ⟨hs.1,?_⟩
  rw [map_sub,slope_tail (q.right _ hy) hr,slope_tail (q.left _ hx) hr,hreg.diff hr q hp hx hy]
  split
  · rename_i he
    rw [one_smul]
    apply Agree.trans _ ((((tail_prefix (q.right y hy)).sub (tail_prefix (q.left x hx))).symm).mono
      (rho_lt (q.left x hx) (q.right y hy) hh))
    intro i hi
    rw [layer,layer_pure,coeff_C_mul_X_pow]
    split
    · subst i; rfl
    exact (layers_agree hv.1 (show i < rho x y by omega)).symm
  · rw [zero_smul,layers_agree hv.1 (show a-r < rho x y by omega)]
    exact Agree.refl _ _

theorem Regular.constant (hr : r < a) (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hreg : Regular r l h) :
    Common (l+h) (fun x => layer (slope r x) 0) := by
  apply q.cross_common
  intro x hx y hy
  exact (hreg x hx y hy).symm 0 (lt_of_lt_of_le (by omega : 0 < a-r) (q.row_min hx hy hp.layers))

end StanleyM3.M3
