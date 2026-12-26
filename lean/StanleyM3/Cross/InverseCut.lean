module
public import StanleyM3.Cross.Inverse

/-! At the shifted mark, subtracting a common multiple of the original
slope leaves exactly the first node times the segment product. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}
variable {W : Fin m → RTree} {P : List RTree} {z z' : RTree}

theorem product_congr {U V : R} (hf : Agree d F G) (hu : Agree d U V)
    (hf' : Agree H F 0) (hv : Agree H V 0) : Agree (H+d) (F*U) (G*V) := by
  rw [← agree_sub,show F*U-G*V=F*(U-V)+(F-G)*V by ring]
  have ht := (agree_sub.mpr hf).vanish_mul hv
  rw [add_comm] at ht
  exact (hf'.vanish_mul (agree_sub.mpr hu)).vanish_add ht

variable (g : Alternate a m s c k w H l h u v x y) (f : Frames a k d x y W P)
include g f

theorem Frames.next_value (b i : Fin m) :
    E (lower (x i) k) H = E (lower (x b) k) H+points k H x b i := by
  apply sub_eq_iff_eq_add'.mp
  have hh := g.early _ (g.left_mem i) _ (g.left_mem b)
  have hv := (hh.mono (Nat.sub_le H 1)).first_eq g.hpos
    (by rw [g.low_order (g.left_mem i)];exact (g.deep le_rfl).2)
    (f.lower_common g.toOpening (g.left_mem i) (g.left_mem b))
  rw [f.lower_head g.toOpening (g.left_mem i) (g.left_mem b),
    extra_eq ((sameThrough_iff hh.order).mp hh H le_rfl g.hpos),sub_self,add_zero] at hv
  exact hv

theorem Frames.shifted_value (b i : Fin m) :
    Agree d (slope (a-k-H) (x i))
      (off P*(W i).P * (E (lower (x b) k) H+points k H x b i)) := by
  have hh := f.transfer g.toOpening (j:=H) (g.left_mem i) (g.deep le_rfl).1
  rw [f.trunk g.half.le g.left_order f.left,f.next_value g b] at hh
  exact hh.mono (by omega)

theorem Frames.truncated_product (b i t : Fin m) :
    Agree (H+d) ((slope (a-k-H) (x b)-slope (a-k-H) (x i))*nodeAt a k x b t)
      ((off P*(W b).P * E (lower (x b) k) H -
        off P*(W i).P * (E (lower (x b) k) H+points k H x b i))*
        (((W b).P-(W t).P)*off P)) := by
  have hb := f.shifted_value g b b
  rw [points_zero,add_zero] at hb
  have hh := f.node g.toOpening b t
  exact product_congr (hb.sub (f.shifted_value g b i)) hh
    (agree_sub.mpr ((f.follow_column g).agree _ (g.left_mem b) _ (g.left_mem i)))
    ((hh.symm.mono (f.height g.toOpening).le).trans (g.nodes_at b t).low)

theorem Frames.inverse_ratio (b i t : Fin m) :
    Agree (H+d) (((W b).P-(W i).P)*(W t).P*points k H x b t)
      (((W b).P-(W t).P)*(W i).P*points k H x b i) := by
  have hk := f.length
  have h₀ := g.B_right b i t (f.follow_column g)
    (by have := g.hpos;have := g.hlt;have := g.triple;omega) g.follow_pair
  have hh := (f.truncated_product g b i t).symm.trans
    ((h₀.mono (by omega)).trans (f.truncated_product g b t i))
  apply Agree.cancel (H:=off P * off P) _ (by simpa using (off_start P).mul (off_start P))
  rw [← agree_sub] at hh ⊢
  convert hh using 1
  ring

theorem Frames.excludes_alternate : False := by
  have hm := g.three
  let b : Fin m := ⟨0,by omega⟩
  let i : Fin m := ⟨1,by omega⟩
  let t : Fin m := ⟨2,by omega⟩
  have hbi : b ≠ i := by simp [b,i]
  have hbt : b ≠ t := by simp [b,t]
  have hit : i ≠ t := by simp [i,t]
  exact inverse_clash (f.size b) (f.size i) (f.size t) (f.inj.ne hbi) (f.inj.ne hbt)
    (f.inj.ne hit) (g.point_ne hbt) (points_pure k H x b t) (points_pure k H x b i)
    (f.inverse_ratio g b i t)

omit f in
theorem Alternate.impossible : False := by
  obtain ⟨d,W,P,f⟩ := g.frames
  exact f.excludes_alternate g

omit g f in
theorem Opening.same (q : Opening a m s c k w H l h u v x y) : Same k x y := by
  rcases q.dichotomy q.paired with ht | ht
  · exact ht
  exact (Alternate.impossible ⟨q,ht⟩).elim

end StanleyM3.Cross
