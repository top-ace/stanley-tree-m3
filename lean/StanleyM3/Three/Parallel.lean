module
public import StanleyM3.Three.RawDisjoint

/-! Simultaneous agreement of the segments of two routes. A mark
returned along such routes agrees below the same weight whenever the
local omitted prefixes and the local marked columns do. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open MvPolynomial (pderiv pderiv_mul)
variable {P Q' P' Q'' : List RTree}

inductive Parallel (n : ℕ) : List RTree → List RTree → Prop
  | nil : Parallel n [] []
  | cons {x y : RTree} {p q : List RTree} :
      x.order = y.order → Agree n x.P y.P → Parallel n p q →
      Parallel n (x :: p) (y :: q)

theorem return_agree (ho : x.order = y.order) (hi : i < x.order)
    (hf : Agree n x.P y.P) (hd : Agree n (pderiv (x.order-i) x.P) (pderiv (y.order-i) y.P)) :
    Agree n (E x i) (E y i) := by
  rw [E,E,Connected.pderiv_Q _ hi,Connected.pderiv_Q _ (hi.trans_eq ho)]
  by_cases hb : i < n
  · have he : complete i (pderiv (x.order-i) x.P) = complete i (pderiv (y.order-i) y.P) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hd _ ((Finset.mem_range.mp hj).trans hb)]
    rw [hf i hb,he]
    exact ((Agree.refl _ _).add hd).add (Agree.refl _ _)
  have hp {F G : R} (hF : Pure i F) (hG : Pure i G) : Agree n F G :=
    fun j hj => (layer_pure_zero hF (by omega)).trans (layer_pure_zero hG (by omega)).symm
  exact ((hp (layer_pure ..) (layer_pure ..)).add hd).add
    (hp (complete_pure ..) (complete_pure ..))

namespace Parallel

theorem refl (n : ℕ) (P : List RTree) : Parallel n P P := by
  induction P with
  | nil => exact .nil
  | cons x p ih => exact .cons rfl (Agree.refl _ _) ih

theorem append (h : Parallel n P Q') (g : Parallel n P' Q'') :
    Parallel n (P++P') (Q'++Q'') := by
  induction h with
  | nil => exact g
  | cons ho he _ ih => exact .cons ho he ih

theorem mono (h : Parallel n P Q') (hi : i ≤ n) : Parallel i P Q' := by
  induction h with
  | nil => exact .nil
  | cons ho he _ ih => exact .cons ho (he.mono hi) ih

theorem length_eq (h : Parallel n P Q') : Path.span P = Path.span Q' := by
  induction h with
  | nil => rfl
  | cons ho _ _ ih => rw [Path.span,Path.span,ho,ih]

theorem product (h : Parallel n P Q') : Agree n (off P) (off Q') := by
  induction h with
  | nil => exact Agree.refl _ _
  | cons _ he _ ih => exact he.mul ih

theorem up (h : Parallel n P Q') (ho : x.order = y.order)
    (hs : Path.span P < i) (hi : i ≤ x.order) (hn : n ≤ x.order)
    (hf : Agree n x.P y.P) (hd : Agree n (pderiv i x.Q) (pderiv i y.Q)) :
    Agree n (Path.plug P x).Q (Path.plug Q' y).Q ∧
    Agree n (pderiv i (Path.plug P x).Q) (pderiv i (Path.plug Q' y).Q) := by
  induction h with
  | nil =>
    exact ⟨((truncate_Q x).mono hn).trans (hf.trans ((truncate_Q y).mono (hn.trans_eq ho)).symm),hd⟩
  | @cons w z p q he hw hp ih =>
    rw [Path.span] at hs
    obtain ⟨hQ,hD⟩ := ih (by omega)
    have hl : (link w (Path.plug p x)).order = (link z (Path.plug q y)).order := by
      rw [order_link,order_link,order_plug,order_plug,hp.length_eq,he,ho]
    have hf' : Agree n (link w (Path.plug p x)).P (link z (Path.plug q y)).P := by
      rw [P_link,P_link];exact hw.mul hQ
    have hd' : Agree n (pderiv i (link w (Path.plug p x)).P)
        (pderiv i (link z (Path.plug q y)).P) := by
      rw [P_link,P_link,pderiv_mul,pderiv_mul,
        Connected.pderiv_of_degree (w.P_degree.trans (by omega : w.order < i)),
        Connected.pderiv_of_degree (z.P_degree.trans (by omega : z.order < i)),
        zero_mul,zero_add,zero_mul,zero_add]
      exact hw.mul hD
    rw [Path.plug,Path.plug]
    have h₀ : n ≤ (link w (Path.plug p x)).order := by rw [order_link,order_plug];omega
    refine ⟨((truncate_Q _).mono h₀).trans
      (hf'.trans ((truncate_Q _).mono (h₀.trans_eq hl)).symm),?_⟩
    have hm : i ≤ (link w (Path.plug p x)).order := by rw [order_link,order_plug];omega
    have hx : (link w (Path.plug p x)).order-i < (link w (Path.plug p x)).order := by omega
    have hh : Agree n (E (link w (Path.plug p x)) ((link w (Path.plug p x)).order-i))
        (E (link z (Path.plug q y)) ((link w (Path.plug p x)).order-i)) := by
      apply return_agree hl hx hf'
      rw [← hl,Nat.sub_sub_self hm]
      exact hd'
    rwa [E,E,← hl,Nat.sub_sub_self hm] at hh

end Parallel
end StanleyM3.Three

