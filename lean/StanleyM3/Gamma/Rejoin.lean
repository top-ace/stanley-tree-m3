module
public import StanleyM3.Gamma.Mismatch

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open StanleyM3.Path
variable {W : Fin m → R}

def weightedP (x : Fin m → RTree) (W : Fin m → R) := ∑ i, (x i).P * W i
def weightedQ (x : Fin m → RTree) (W : Fin m → R) := ∑ i, (x i).Q * W i

theorem weighted_complete (hp : ∀ i, Pure n (W i)) (ho : ∀ i, (x i).order=d) :
    weightedQ x W = weightedP x W + complete (d+n) (weightedP x W) := by
  rw [weightedQ,weightedP,Path.complete_sum,← Finset.sum_add_distrib]
  exact sum_congr rfl fun i _ => by
    rw [Q_eq,add_mul,U,ho,complete_product _ (hp i) (by omega),Nat.add_sub_cancel]

theorem weighted_raise (hp : ∀ i, Pure n (W i)) (hx : ∀ i, (x i).order=d)
    (hy : ∀ i, (y i).order=d) (he : weightedP x W=weightedP y W) (p : List RTree) :
    weightedP (plug p ∘ x) W = weightedP (plug p ∘ y) W ∧
    weightedQ (plug p ∘ x) W = weightedQ (plug p ∘ y) W := by
  induction p with
  | nil =>
    exact ⟨he,by change weightedQ x W=weightedQ y W;rw [weighted_complete hp hx,weighted_complete hp hy,he]⟩
  | cons t p ih =>
    have eq (z : Fin m → RTree) :
        weightedP (plug (t::p) ∘ z) W = t.P * weightedQ (plug p ∘ z) W := by
      simp only [weightedP,weightedQ,Function.comp_def,plug,P_link,mul_assoc,Finset.mul_sum]
    have h : weightedP (plug (t::p) ∘ x) W = weightedP (plug (t::p) ∘ y) W := by rw [eq,eq,ih.2]
    refine ⟨h,?_⟩
    have h₁ (z : Fin m → RTree) (hz : ∀ i, (z i).order=d) :
        ∀ i, ((plug (t::p) ∘ z) i).order = span (t::p)+d := fun i => by
      rw [Function.comp_apply,order_plug,hz]
    rw [weighted_complete hp (h₁ _ hx),weighted_complete hp (h₁ _ hy),h]

theorem weighted_truncate (hp : ∀ i, Pure n (W i)) (hx : ∀ i, (x i).order=d)
    (p : List RTree) :
    Agree (d+n) (weightedQ (plug p ∘ x) W) (weightedP x W * off p) := by
  rw [weightedQ,weightedP,Finset.sum_mul]
  apply agree_sum
  intro i _
  have hu := ((truncate_Q (plug p (x i))).mono
    (show (x i).order ≤ (plug p (x i)).order by rw [order_plug];omega)).trans (truncate_path p (x i))
  rw [hx i] at hu
  rw [Function.comp_apply,mul_right_comm (x i).P, mul_comm (x i).P,← agree_sub,← sub_mul]
  exact (agree_sub.mpr hu).vanish_mul (weight_pure (hp i)).low

theorem weighted_degree (hp : ∀ i, Pure n (W i)) (hx : ∀ i, (x i).order=d) (hd : 0 < d) :
    (wt (weightedP x W)).natDegree < d+n := by
  rw [weightedP,map_sum]
  apply lt_of_le_of_lt (b:=d-1+n) _ (by omega)
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  rw [map_mul,hp i]
  exact natDegree_mul_le.trans (Nat.add_le_add (Nat.le_pred_of_lt
    ((x i).P_degree.trans_eq (hx i))) (natDegree_C_mul_X_pow_le ..))

theorem rejoin (hp : ∀ i, Pure n (W i)) (hx : ∀ i, (x i).order=d)
    (hy : ∀ i, (y i).order=d) (hd : 0 < d) (p : List RTree)
    (he : Agree (d+n) (weightedQ (plug p ∘ x) W) (weightedQ (plug p ∘ y) W)) :
    weightedQ (plug p ∘ x) W = weightedQ (plug p ∘ y) W := by
  have h := ((weighted_truncate hp hx p).symm.trans he).trans (weighted_truncate hp hy p)
  have e := (h.cancel (off_start _)).eq_of_bound (weighted_degree hp hx hd) (weighted_degree hp hy hd)
  exact (weighted_raise hp hx hy e p).2

end StanleyM3.Gamma
