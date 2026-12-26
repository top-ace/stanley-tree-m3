module
public import StanleyM3.Cross.Room

/-! A recorded endpoint in the paired descent. The endpoint is J,
the last single step has order d, and e is the first contact there.
The original contacts have all dropped by H−e. -/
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

structure Record (a m s c k w H J d e : ℕ) (l h u v : Multiset RTree)
    (x y W : Fin m → RTree) (P : Fin m → List RTree) : Prop
    extends Opening a m s c k w H l h u v x y where
  endpoint : k ≤ J
  width : d ≤ k
  positive_e : 0 < e
  reduced : e ≤ H
  height : e < d
  half_J : 2*J < a
  room_J : (m-1)*(J+(H-e))+s+k < w
  high_diag : ∀ i,J < orders x y i
  history : (J=k ∧ e=H) ∨ (d ≤ H ∧ k+d ≤ J)
  size : ∀ i,(W i).order=d
  inj : Function.Injective W
  length : ∀ i,span (P i)+d=J
  side : ∀ i,∀ z ∈ P i,z.order ≤ k
  earlier : ∀ i j,Agree d (off (P i)) (off (P j))
  present_J : ∀ z ∈ l+h, Present z J
  same_J : ∀ i,SameThrough (x i) (y i) J
  route_J : ∀ i, route (x i) J = P i ++ [W i]
  contacts : ∀ i j, i ≠ j →
    Starts (heights k x i j-(H-e)) ((W i).P-(W j).P)

structure Mismatch (a m s c k w H J d e δ : ℕ) (l h u v : Multiset RTree)
    (x y W : Fin m → RTree) (P : Fin m → List RTree) : Prop
    extends Record a m s c k w H J d e l h u v x y W P where
  distance : 0 < δ
  short : δ ≤ e
  limit : ∀ i,J+δ ≤ orders x y i
  beyond : J < a-J-δ
  half_next : 4 ≤ m → 2*(J+δ) < a
  prior : Known l h J (δ-1)
  arrives : ∀ z ∈ l+h,Present (lower z J) δ
  wrong : ∃ i,underneath J δ (x i) ≠ underneath J δ (y i)

theorem span_le (P : List RTree) (hz : z ∈ P) : z.order ≤ span P := by
  induction P with
  | nil => simp at hz
  | cons v P ih =>
    rw [span]
    rcases List.mem_cons.mp hz with rfl|hz
    · omega
    exact (ih hz).trans (by omega)

theorem Frames.leading (f : Frames a k d x y W P) (g : Opening a m s c k w H l h u v x y)
    (i j : Fin m) (hi : i ≠ j) :
    Starts (heights k x i j) ((W i).P-(W j).P) := by
  have hv' := gamma_start (k:=k) (x:=x i) (y:=x j) (g.paired.unique.ne hi.symm)
  have he := ((f.upper j).sub (f.upper i))
  rw [← mul_sub,mul_comm] at he
  have h₁ := starts (sub_ne_zero.mpr (show (W j).P ≠ (W i).P from
    P_injective.ne (f.inj.ne hi.symm)))
  have hc := rho_lt (f.size i) (f.size j) (f.inj.ne hi)
  have hh := (h₁.mul (off_start P)).congr (he.symm.mono (by rw [add_zero];exact hc))
  have ht := hh.first_eq.symm.trans hv'.first_eq
  have h₂ := h₁.neg
  rw [add_zero] at ht
  rw [neg_sub] at h₂
  rw [heights,← ht];exact h₂

theorem Frames.record (f : Frames a k d x y W P) (g : Opening a m s c k w H l h u v x y) :
    Record a m s c k w H k d H l h u v x y W (fun _ => P) := by
  have hh := f.length
  refine ⟨g,le_rfl,by omega,g.hpos,le_rfl,f.height g,g.half,?_,?_,.inl ⟨rfl,rfl⟩,f.size,
    f.inj,fun _ => f.length,fun _ _ hz => (span_le P hz).trans (by omega),
    fun _ _ => Agree.refl _ _,fun _ hz => g.present hz,g.pair_route,?_,?_⟩
  · rw [Nat.sub_self,Nat.add_zero]
    have hm := g.three
    have hw := g.roomy
    have h₁ : (m-1)*k+k=m*k := by rw [← Nat.succ_mul,show (m-1).succ=m by omega]
    omega
  · intro i
    have := (g.order_bounds i).1;omega
  · intro i
    have he : plug (P++[W i]) (lower (x i) k) = x i := by
      rw [plug_append]
      exact (f.left i).symm
    have h₁ : span (P++[W i]) = k := by
      rw [span_append,span,span,add_zero,f.size,f.length]
    exact (identify (g.half.le.trans_eq (g.left_order i).symm) h₁ he).1
  intro i j hi
  rw [Nat.sub_self,Nat.sub_zero]
  exact f.leading g i j hi

end StanleyM3.Cross
