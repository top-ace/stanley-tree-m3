module
public import StanleyM3.Pairing.Forbidden

/-! On the leading labels, all elementary functions below the top
degree agree. Translation by the value in a chosen row therefore gives
the entire opposite product with a minus sign. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e : ℕ} {f g : RTree → R} {ε : ℚ}

theorem leading_sel (w : Stage a m s k L e l h u) (hf : Supports a L e (l+h) f)
    (hg : ∀ x ∈ l+h, WeightAt (f x) k (g x)) (hj : j < m) :
    sel g l j = sel g h j := by
  have he (s : Multiset RTree) (hs : ∀ x ∈ s, x ∈ l+h) :
      layer (sel f s j) (j*k) = sel g s j := by
    have hh := lin_leading (l := s) (g := fun _ => 1) (g' := fun _ => 1) (i := 0)
      (f := f) (f' := g) (fun _ _ => ⟨fun _ h => by omega,by simp [layer]⟩)
      (fun x hx => hg x (hs _ hx)) j
    simpa only [linProd,map_one,sel,mul_zero,zero_add] using hh.value
  rw [← he l (fun _ hx => Multiset.mem_add.mpr (.inl hx)),
    ← he h (fun _ hx => Multiset.mem_add.mpr (.inr hx))]
  exact w.sel_agree hf j _ (Nat.mul_lt_mul_of_pos_right hj w.positive)

theorem shift_labels (p : Pair a m s l h u u) (hs : ∀ j < m, sel g l j = sel g h j)
    (A : R) :
    product (fun x => g x - A) l - product (fun x => g x - A) h =
    product g l-product g h := by
  have he : linProd g (fun _ => 1) l-linProd g (fun _ => 1) h =
      C (product g l - product g h) := by
    ext i : 2
    rw [coeff_sub]
    by_cases hi : i = 0
    · rw [hi,lin_zero,lin_zero,coeff_C_zero]
    rw [coeff_C,ite_eq_right hi]
    by_cases hm : i ≤ m
    · rw [lin_sel _ _ (hm.trans_eq p.lenL.symm),lin_sel _ _ (hm.trans_eq p.lenR.symm),
        p.lenL,p.lenR,hs _ (by omega),sub_self]
    rw [coeff_eq_zero_of_natDegree_lt ((lin_degree _ _ _).trans_lt (by rw [p.lenL];omega)),
      coeff_eq_zero_of_natDegree_lt ((lin_degree _ _ _).trans_lt (by rw [p.lenR];omega)),sub_self]
  have ht := congrArg (eval (-A)) he
  rw [eval_sub,lin_eval,lin_eval,eval_C] at ht
  simpa only [mul_one,sub_eq_add_neg] using ht

def relative (f : RTree → R) (x y : RTree) := f y-f x

namespace Probe
variable (p : Probe a m s k L e l h u ε f g)
include p

theorem selected (z : ℚ) (hj : j < m) :
    sel (fun x => label k x + scalar z * g x) l j =
      sel (fun x => label k x + scalar z * g x) h j := by
  apply leading_sel p.toStage
    ((p.toStage.theta (.inl p.later)).plus (p.support.scale (low_const _ z))) _ hj
  intro x hx
  have he := (weight_pure (pure_scalar z)).mul (p.lead x hx)
  rw [Nat.zero_add] at he
  exact (weight_pure (layer_pure x.P k)).add he

theorem relative_product (hx : x ∈ l) :
    linProd (label k) g l - linProd (label k) g h =
      -linProd (relative (label k) x) (relative g x) h := by
  apply scalar_ext
  intro z
  let F := fun y => label k y + scalar z * g y
  have hz : product (fun y => F y-F x) l = 0 :=
    Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨x,hx,sub_self _⟩)
  have ht := shift_labels p.toPair (fun _ hj => p.selected z hj) (F x)
  change product (fun y => F y-F x) l - product (fun y => F y-F x) h = _ at ht
  rw [hz,zero_sub] at ht
  rw [eval_sub,lin_eval,lin_eval,eval_neg,lin_eval,← ht]
  have he : (fun y => F y-F x) =
      (fun y => relative (label k) x y + scalar z * relative g x y) := by
    funext y
    unfold F relative
    ring
  rw [he]

theorem relative_delta (hx : x ∈ l) (q : ℕ) :
    deltaAt k l h g q =
      -(linProd (relative (label k) x) (relative g x) h).coeff q := by
  rw [deltaAt,p.relative_product hx,coeff_neg]

end Probe
end StanleyM3.Pairing

