module
public import StanleyM3.Cross.AffineNodes

/-! The last step before the first failure. Every pair has a common
frame of order d after exactly the same preceding path. -/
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

structure Frames (a k d : ℕ) (x y W : Fin m → RTree) (P : List RTree) : Prop where
  size : ∀ i, (W i).order = d
  inj : Function.Injective W
  length : span P + d = k
  shape : ∀ i, kind k (x i) = plug P (W i)
  left : ∀ i, x i = plug P (link (W i) (lower (x i) k))
  right : ∀ i, y i = plug P (link (W i) (lower (y i) k))
  left_size : ∀ i, (lower (x i) k).order = a-k
  right_size : ∀ i, (lower (y i) k).order = a-k

theorem Opening.frames (g : Opening a m s c k w H l h u v x y) :
    ∃ d W P, Frames a k d x y W P := by
  let b : Fin m := ⟨0,by have := g.three;omega⟩
  obtain ⟨r,hp⟩ := previous (g.present (g.left_mem b)) g.positive
  have hr := hp.2.2.1
  have hk := g.half
  let P := route (x b) r
  have h₁ : span P = r := hp.1.spec.1
  have h₀ (z) (hz : z ∈ l+h) :
      ∃ W : RTree, W.order=k-r ∧ kind k z = plug P W ∧ z = plug P (link W (lower z k)) := by
    have hc := g.table.consecutive g.maximal hk (g.left_mem b) hz hp
    have hs := g.failure.before.upper.same hz (g.left_mem b)
      ((g.maximal z hz).trans (g.left_order b).symm)
    have he : route z r=P := hs.route_eq (by omega) (by rw [g.maximal z hz];omega)
    obtain ⟨W,_,hw,ho,ht⟩ := segment hc (by rw [g.maximal z hz];omega)
    have hq := hc.1.spec.2
    rw [he,hw] at hq
    rw [he] at ht
    exact ⟨W,ho,ht,hq.symm⟩
  choose W hW using (fun i => h₀ (x i) (g.left_mem i))
  have h₂ (z) (hz : z ∈ l+h) : (lower z k).order = a-k := by
    have := (g.present hz).add_order
    rw [g.maximal z hz] at this;omega
  refine ⟨k-r,W,P,fun i => (hW i).1,?_,by omega,fun i => (hW i).2.1,fun i => (hW i).2.2,
    ?_,fun i => h₂ _ (g.left_mem i),fun i => h₂ _ (g.right_mem i)⟩
  · intro i j e
    exact g.paired.unique ((hW i).2.1.trans ((congrArg (plug P) e).trans (hW j).2.1.symm))
  intro i
  obtain ⟨U,_,he,hu⟩ := h₀ _ (g.right_mem i)
  have hv : U=W i := plug_injective P (he.symm.trans ((g.paired.same i).trans (hW i).2.1))
  rwa [hv] at hu

variable {W : Fin m → RTree} {P : List RTree}

theorem Frames.prefixQ (f : Frames a k d x y W P) {z : Fin m → RTree}
    (ht : ∀ i, z i = plug P (link (W i) (lower (z i) k)))
    (hz : ∀ i, (lower (z i) k).order = a-k) (i : Fin m) :
    Agree (a-k+d) (z i).Q (off P*(W i).P*(lower (z i) k).Q) := by
  have ho : (link (W i) (lower (z i) k)).order = a-k+d := by
    rw [order_link,f.size,hz,add_comm]
  have he := truncate_path P (link (W i) (lower (z i) k))
  rw [ho,← ht i,P_link,← mul_assoc] at he
  exact ((truncate_Q _).mono (by rw [ht i,order_plug,ho];omega)).trans he

theorem Frames.upper (f : Frames a k d x y W P) (i : Fin m) :
    Agree d (kind k (x i)).P (off P*(W i).P) := by
  rw [f.shape,← f.size i]
  exact truncate_path _ _

end StanleyM3.Cross
