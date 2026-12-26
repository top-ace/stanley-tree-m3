module
public import StanleyM3.Cross.Frames
public import StanleyM3.HFT.ProfileMinors

/-! Transfer noncollinearity of the weight coefficients from integer
profiles to R, for both the ordinary and inverse series. -/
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

open HFT.IntegralTree (embed injective)
open HFT.Profiles (entries embed_entries nonzero_minor)

def profile (v : Bool) (z : RTree) (i : ℕ) := embed (entries v z i)

theorem plain (z : RTree) (i : ℕ) : profile false z i = layer z.P i := by
  rw [profile,embed_entries];rfl

theorem profile_clash (v : Bool) {x y z : RTree} (hx : x.order = d) (hy : y.order = d)
    (hz : z.order = d) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ha : A ≠ 0)
    (he : ∀ i < d, (profile v x i - profile v y i)*A =
      (profile v x i - profile v z i)*B) : False := by
  obtain ⟨i,j,hn⟩ := nonzero_minor v hxy hxz hyz (hx.trans hy.symm) (hx.trans hz.symm)
  apply hn
  apply injective
  simp only [map_mul,map_sub]
  have h₁ := he i (i.property.2.trans_eq hx)
  have h₂ := he j (j.property.2.trans_eq hx)
  apply mul_right_cancel₀ ha
  unfold profile at *
  linear_combination -(embed (entries v z j)-embed (entries v x j))*h₁ +
    (embed (entries v z i)-embed (entries v x i))*h₂

theorem plain_clash {x y z : RTree} (hx : x.order = d) (hy : y.order = d)
    (hz : z.order = d) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ha : A ≠ 0) (hA : Pure H A) (hB : Pure H B)
    (he : Agree (H+d) ((x.P-y.P)*A) ((x.P-z.P)*B)) : False := by
  apply profile_clash false hx hy hz hxy hxz hyz ha (B:=B)
  intro i hi
  have hv := he (i+H) (by omega)
  rw [split_pure hA,split_pure hB,ite_eq_left (Nat.le_add_left _ _),
    ite_eq_left (Nat.le_add_left _ _),Nat.add_sub_cancel,layer_sub,layer_sub] at hv
  rw [plain,plain,plain]
  exact hv

theorem aff_power (he : Agree d F G) (hA : Pure H A) : Agree (H+d) (F*A) (G*A) := by
  rw [← agree_sub,← sub_mul,add_comm]
  exact (agree_sub.mpr he).vanish_mul (Pairing.weight_pure hA).low

variable {W : Fin m → RTree} {P : List RTree}

theorem Frames.height (f : Frames a k d x y W P)
    (g : Opening a m s c k w H l h u v x y) : H < d := by
  obtain ⟨i,j,hn,he⟩ := g.achieved
  by_contra! hd
  rw [he] at hd
  have hh := (agree_sub.mp (gamma_start (k:=k) (x:=x i) (y:=x j) (g.paired.unique.ne hn.symm)).1).mono hd
  rw [f.shape,f.shape,← f.size j] at hh
  exact f.inj.ne hn.symm (restore_segment P ((f.size j).trans (f.size i).symm) hh)

theorem Frames.node (f : Frames a k d x y W P)
    (g : Opening a m s c k w H l h u v x y) (b i : Fin m) :
    Agree d (nodeAt a k x b i) (((W b).P-(W i).P)*off P) := by
  have hk := f.length
  have he := (f.upper b).sub (f.upper i)
  rw [← mul_sub,mul_comm (off P)] at he
  refine Agree.trans ?_ he
  intro j hj
  rw [nodeAt,grad,g.slope_layer (g.left_mem i) (g.left_mem b) (by omega),gamma,gamma,layer_sub]

theorem Frames.double_height (f : Frames a k d x y W P)
    (z : Alternate a m s c k w H l h u v x y) : 2*H < d := by
  have hk := f.length
  have hm := z.three
  by_contra! hd
  let b : Fin m := ⟨0,by omega⟩
  let i : Fin m := ⟨1,by omega⟩
  let j : Fin m := ⟨2,by omega⟩
  have hbi : b ≠ i := by simp [b,i]
  have hbj : b ≠ j := by simp [b,j]
  have hij : i ≠ j := by simp [i,j]
  let A := points k H x b j
  let B := points k H x b i
  have hA : Pure H A := points_pure .. 
  have hB : Pure H B := points_pure ..
  have he := (z.node_ratio b i j).mono (show H+d ≤ H+min k (2*H) by omega)
  have hv := (aff_power (f.node z.toOpening b i).symm hA).trans
    (he.trans (aff_power (f.node z.toOpening b j) hB))
  rw [mul_right_comm _ (off P) A,mul_right_comm _ (off P) B] at hv
  exact plain_clash (f.size b) (f.size i) (f.size j) (f.inj.ne hbi) (f.inj.ne hbj) (f.inj.ne hij)
    (z.point_ne hbj) hA hB (hv.cancel (off_start _))

end StanleyM3.Cross
