module
public import StanleyM3.Pairing.Newton

/-! The first label comparison. Leading label products differ only in
their constant term. If the multisets differ then the signed product
is nonzero, all cross orders equal k, and their sum is mk. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset

def bracket {S : Type*} [AddCommGroup S] (l h : Multiset RTree) (f : RTree → S) :=
  (l.map f).sum - (h.map f).sum

def labelDelta (k : ℕ) (l h : Multiset RTree) :=
  product (label k) l - product (label k) h

theorem Gamma.label_poly (g : Gamma a m s k l h u) :
    linProd (label k) (fun _ => 1) l - linProd (label k) (fun _ => 1) h =
      C (labelDelta k l h) := by
  ext i : 2
  rw [coeff_sub]
  by_cases hi : i = 0
  · rw [hi,lin_zero,lin_zero,coeff_C_zero]
    rfl
  rw [coeff_C,ite_eq_right hi]
  by_cases hm : i ≤ m
  · rw [lin_sel _ _ (hm.trans_eq g.lenL.symm),lin_sel _ _ (hm.trans_eq g.lenR.symm),
      g.lenL,g.lenR,g.sel (by omega),sub_self]
  rw [coeff_eq_zero_of_natDegree_lt ((lin_degree _ _ _).trans_lt (by rw [g.lenL];omega)),
    coeff_eq_zero_of_natDegree_lt ((lin_degree _ _ _).trans_lt (by rw [g.lenR];omega)),sub_self]

theorem lin_roots (f : RTree → R) (l : Multiset RTree) :
    (linProd f (fun _ => 1) l).roots = (l.map f).map Neg.neg := by
  rw [← roots_multiset_prod_X_sub_C ((l.map f).map Neg.neg)]
  simp only [linProd,Multiset.map_map,Function.comp_def,map_neg,sub_neg_eq_add,
    map_one,mul_one,add_comm]

theorem Gamma.last_power (g : Gamma a m s k l h u) :
    bracket l h (fun z => label k z ^ m) = (-1)^(m+1)*(m:R)*labelDelta k l h := by
  obtain ⟨xs,hx⟩ := listing l g.lenL
  obtain ⟨ys,hy⟩ := listing h g.lenR
  let Xs := fun i => label k (xs i)
  let Ys := fun i => label k (ys i)
  have hm : 0 < m := by have := g.three; omega
  have hh : ∀ j < m, Moments.elem Xs j = Moments.elem Ys j := by
    intro j hj
    exact (elem_sel (RingHom.id R) hx (label k) hj.le).trans
      ((congrArg (RingHom.id R) (g.sel hj)).trans
        (elem_sel (RingHom.id R) hy (label k) hj.le).symm)
  have hp : ∀ j < m, Moments.power Xs j = Moments.power Ys j :=
    fun j hj => Moments.power_of_elem (fun i hi => hh i (hi.trans_lt hj))
  have he : labelDelta k l h = Moments.elem Xs m - Moments.elem Ys m := by
    rw [labelDelta,product,product,list_prod hx,list_prod hy,elem_prod,elem_prod]
  rw [bracket,list_sum hx,list_sum hy,he]
  change Moments.power Xs m - Moments.power Ys m = _
  rw [Moments.newton_power Xs hm,Moments.newton_power Ys hm,mul_sub]
  have eq := fun a (ha : a ∈ (antidiagonal m).filter
    (fun a => a.1 ∈ Set.Ioo (0:ℕ) m)) =>
      show (-1:R)^a.1 * Moments.elem Xs a.1 * Moments.power Xs a.2 =
        (-1:R)^a.1 * Moments.elem Ys a.1 * Moments.power Ys a.2 from by
        obtain ⟨ha,hb⟩ := mem_filter.mp ha
        have := mem_antidiagonal.mp ha
        obtain ⟨h₁,h₂⟩ := Set.mem_Ioo.mp hb
        rw [hh _ h₂,hp _ (by omega)]
  rw [Finset.sum_congr rfl eq,sub_sub_sub_cancel_right]

structure Unmatched (a m s k : ℕ) (l h u : Multiset RTree) : Prop extends Gamma a m s k l h u where
  mismatch : l.map (label k) ≠ h.map (label k)

namespace Unmatched
variable (w : Unmatched a m s k l h u)
include w

theorem nonzero : labelDelta k l h ≠ 0 := by
  intro he
  have h := w.label_poly
  rw [he,map_zero,sub_eq_zero] at h
  have hh := congrArg Polynomial.roots h
  rw [lin_roots,lin_roots] at hh
  apply w.mismatch
  simpa only [Multiset.map_map,Function.comp_def,neg_neg,Multiset.map_id'] using
    congrArg (Multiset.map Neg.neg) hh

theorem disjoint (hx : x ∈ l) (hy : y ∈ h) : label k x ≠ label k y := by
  intro he
  have h := congrArg (eval (-label k x)) w.label_poly
  rw [eval_sub,eval_C,lin_eval,lin_eval] at h
  have hz (t : Multiset RTree) (z : RTree) (hm : z ∈ t) (he : label k x = label k z) :
      product (fun y => label k y + -label k x * 1) t = 0 :=
    Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨z,hm,by rw [he,mul_one,add_neg_cancel]⟩)
  rw [hz _ _ hx rfl,hz _ _ hy he,sub_zero] at h
  exact w.nonzero h.symm

theorem row (hx : x ∈ l) (hy : y ∈ h) : rho x y = k :=
  w.labels_ne hx hy (w.disjoint hx hy)

theorem gap_eq : gap l h u u = m*k := by
  obtain ⟨x,hx⟩ := w.exists_left
  rw [← w.row_sum hx,show h.map (rho x) = h.map (fun _ => k) from
    Multiset.map_congr rfl fun _ hy => w.row hx hy]
  simp [w.lenR]

end Unmatched
end StanleyM3.Pairing

