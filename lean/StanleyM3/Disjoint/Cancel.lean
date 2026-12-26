module
public import StanleyM3.Disjoint.Mirror

/-! Recover the opposite-sum cancellation for the path product. At
the first record the omitted polynomial has degree strictly below
the cut length, which resolves the low initial completion case. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k d b i j n e w : ℕ} {l h u v : Multiset RTree}
variable {x y z : RTree} {F G : Series}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}
variable {X₀ Y₀ : Fin m → RTree} {p₀ : Fin m → ℕ} {σ : ℕ}
open Obstruction (skipCost skipCost_coeff)
variable {S : Finset ℕ} {D : ℕ → ℕ} {N : ℕ}
variable {P Q : Fin m → Fin m}
variable {I J : Fin m}

theorem geom_P_degree (x : RTree) : (geom x.P).natDegree < x.order :=
  natDegree_map_le.trans_lt x.P_degree

theorem Close.full (h : Close d F G) (hf : F.natDegree < d) (hg : G.natDegree < d) :
    F=G := by
  ext i : 2
  rcases lt_or_ge i d with hi|hi
  · exact h.coeff hi
  rw [coeff_eq_zero_of_natDegree_lt (hf.trans_le hi),coeff_eq_zero_of_natDegree_lt (hg.trans_le hi)]

theorem Cancel.mono {F : RTree → Series} (h : Cancel n X₀ Y₀ I J F)
    (hn : d ≤ n) : Cancel d X₀ Y₀ I J F := Close.mono h hn

theorem Cancel.of_close {F G : RTree → Series} (h : Cancel n X₀ Y₀ I J F)
    (h₁ : Close n (F (Y₀ I)-F (X₀ I)) (G (Y₀ I)-G (X₀ I)))
    (h₂ : Close n (F (X₀ J)-F (Y₀ J)) (G (X₀ J)-G (Y₀ J))) :
    Cancel n X₀ Y₀ I J G := (h₁.symm.trans h).trans h₂

namespace Duo
variable (g : Duo r e w X₀ Y₀ p₀)
include g

theorem initial_full (hb : r.b = k) (hc : Cancel r.d X₀ Y₀ I J r.L) :
    r.L (Y₀ I)-r.L (X₀ I) = r.L (X₀ J)-r.L (Y₀ J) := by
  let C := pathProd (X₀ I) (r.b-r.d)
  have hr (x) (hx : x ∈ l+h) : r.L x=C*r.Rseg x := by
    rw [Record.L,r.current_path hx,pathProd,Path.product,Record.initial_route hb hx (g.left_all I)]
    rfl
  have hp (x) (hx : x ∈ l+h) : (r.Rseg x).natDegree < r.d :=
    (geom_P_degree _).trans_eq (r.order hx)
  have ht : (C.coeff 0) ≠ 0 := (path_zero ..).trans_ne one_ne_zero
  unfold Cancel at hc
  rw [hr _ (g.right_all I),hr _ (g.left_all I),hr _ (g.left_all J),hr _ (g.right_all J),
    ← mul_sub,← mul_sub] at hc ⊢
  have he := (hc.cancel ht).full
    ((natDegree_sub_le ..).trans_lt (max_lt (hp _ (g.right_all I)) (hp _ (g.left_all I))))
    ((natDegree_sub_le ..).trans_lt (max_lt (hp _ (g.left_all J)) (hp _ (g.right_all J))))
  rw [he]

theorem initial_cancel (hb : r.b=k) (hm : Mirror r r e σ X₀ Y₀ I J) (hi : p₀ I=r.geo) :
    Cancel (p₀ I+σ+1) X₀ Y₀ I J r.L := by
  have hσ := hm.width.bound
  have he := g.next.bounded
  have ht := hm.E.mono (show min k (p₀ I+σ+1) ≤ r.geo+(r.geo+1) by omega)
  have hh (x) (hx : x ∈ l+h) (y) (hy : y ∈ l+h) :
      Close k (r.slope x - r.slope y) (r.L x - r.L y) := by
    rw [r.slope_initial hb hx hy]
    exact Close.plus (dvd_mul_left _ _) _
  have hd := ht.of_close (G := r.L)
    ((hh _ (g.right_all I) _ (g.left_all I)).mono (min_le_left ..))
    ((hh _ (g.left_all J) _ (g.right_all J)).mono (min_le_left ..))
  rcases le_total (p₀ I+σ+1) k with hk|hk
  · exact hd.mono (by omega)
  rw [min_eq_left hk] at hd
  rw [Cancel,g.initial_full hb (hd.mono g.trail.small)]
  exact Close.refl ..

theorem later_cancel {u : Record q} (old : Trail q false u) (adj : u.Next (r.b-u.b))
    (h : Mirror r t e σ X₀ Y₀ I J)
    (hp : r.b-u.b=u.geo →
      u.γ (Y₀ I)-u.γ (X₀ I)=u.γ (X₀ J)-u.γ (Y₀ J)) (hi : p₀ I ≤ t.geo) :
    Cancel (p₀ I+σ+1) X₀ Y₀ I J r.L := by
  have ht : r.b=u.b+(r.b-u.b) := by have := adj.pos;omega
  have hg := h.width.bound
  have he := g.next.bounded
  have hv := (g.touch I).high
  have hn : p₀ I+σ+1 ≤ r.d+r.geo := by omega
  have hx := g.left_all I
  have h₁ := (adj.slope_later ht old (g.right_all I) (g.left_all I) hx).mono hn
  have h₂ := (adj.slope_later ht old (g.left_all J) (g.right_all J) hx).mono hn
  have hh := (h₁.symm.trans (h.E.mono (by omega))).trans h₂
  by_cases hq : r.b-u.b=u.geo
  · rw [hp hq,Close,add_sub_add_right_eq_sub] at hh
    exact hh
  rw [Record.correction,ite_eq_right hq,mul_zero,mul_zero,add_zero,add_zero] at hh
  exact hh

end Duo
end StanleyM3.Disjoint
