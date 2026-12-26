module
public import StanleyM3.Cross.Strict

/-! Isolating the final single segment at the new paired position. -/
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

variable {e δ : ℕ} {W : Fin m → RTree} {P : Fin m → List RTree} {z z' : RTree} {t : Fin m}
variable (q : Record a m s c k w H J d e l h u v x y W P)

variable {g : ℕ}
variable (p₀ : Step a m s c k w H J d e δ g l h u v x y W P)

def join (x : Fin m → RTree) (J : ℕ) (T : List RTree) (i : Fin m) := route (x i) J ++ T

structure Pieces (a m s c k w H J d e δ g D : ℕ) (l h u v : Multiset RTree)
    (x y W : Fin m → RTree) (P : Fin m → List RTree)
    (U : Fin m → RTree) (T : List RTree) : Prop
    extends Step a m s c k w H J d e δ g l h u v x y W P where
  total : span T+D=δ
  size_new : ∀ i,(U i).order=D
  upper_new : ∀ i,underneath J δ (x i)=plug T (U i)
  route_new : ∀ i,route (lower (x i) J) δ=T++[U i]

include p₀ in
theorem Step.pieces :
    ∃ D U T,Pieces a m s c k w H J d e δ g D l h u v x y W P U T := by
  let b : Fin m := ⟨0,by have := p₀.three;omega⟩
  obtain ⟨r,hp⟩ := previous (p₀.change.present _ (p₀.left_mem b)) p₀.distance
  have hr := hp.2.2.1
  have hk := p₀.lower_half
  let T := route (lower (x b) J) r
  have h₁ : span T=r := hp.1.spec.1
  have h₀ (i : Fin m) : ∃ U : RTree,U.order=δ-r ∧
      underneath J δ (x i)=plug T U ∧ route (lower (x i) J) δ=T++[U] := by
    have hh := p₀.change.prior _ (p₀.left_mem i) _ (p₀.left_mem b)
    have hc : Consecutive (lower (x i) J) r δ :=
      ⟨(hh.present r (by omega)).mpr hp.1,p₀.change.present _ (p₀.left_mem i),hr,
        fun j hj hv hn => hp.2.2.2 j hj hv ((hh.present _ (by omega)).mp hn)⟩
    have he : route (lower (x i) J) r=T :=
      hh.route_eq (by omega) (by rw [p₀.left_below];omega)
    obtain ⟨U,hu,_,ho,ht⟩ := segment hc (by rw [p₀.left_below];omega)
    rw [he] at ht hu
    exact ⟨U,ho,ht,hu⟩
  choose U hU using h₀
  exact ⟨δ-r,U,T,p₀,by omega,fun i => (hU i).1,fun i => (hU i).2.1,
    fun i => (hU i).2.2⟩

variable {D : ℕ} {U : Fin m → RTree} {T : List RTree}
variable (f : Pieces a m s c k w H J d e δ g D l h u v x y W P U T)
include f

theorem Pieces.distinct_new : Function.Injective U := by
  intro i t he
  by_contra hi
  apply f.distinct hi
  rw [f.upper_new,f.upper_new,he]

theorem Pieces.length_new (i : Fin m) : span (join x J T i)+D=J+δ := by
  rw [join,span_append,(f.present_J _ (f.left_mem i)).spec.1,add_assoc,f.total]

theorem Pieces.side_new (i : Fin m) (z : RTree) (hz : z ∈ join x J T i) : z.order ≤ k := by
  rcases List.mem_append.mp hz with hp|ht
  · rw [f.route_J] at hp
    rcases List.mem_append.mp hp with hp|hw
    · exact f.side i z hp
    rw [List.mem_singleton.mp hw,f.size]
    exact f.width
  have := f.total
  have := f.short
  have := f.height
  have := f.width
  exact (span_le T ht).trans (by omega)

theorem Pieces.earlier_new (i t : Fin m) :
    Agree D (off (join x J T i)) (off (join x J T t)) := by
  rw [join,join,off_append,off_append]
  have := f.total
  have := f.short
  exact ((f.trunks (f.left_mem i) (f.left_mem t)).mono (by omega)).mul (Agree.refl _ _)

theorem Pieces.route_join (i : Fin m) : route (x i) (J+δ)=join x J T i ++ [U i] := by
  have hh : span (join x J T i ++ [U i])=J+δ := by
    rw [span_append,span,span,add_zero,f.size_new,f.length_new]
  have he : plug (join x J T i ++ [U i]) (lower (lower (x i) J) δ)=x i := by
    rw [join,List.append_assoc,← f.route_new,plug_append,
      (f.change.present _ (f.left_mem i)).spec.2,(f.present_J _ (f.left_mem i)).spec.2]
  exact (identify (f.next_half.le.trans_eq (f.left_order i).symm) hh he).1

end StanleyM3.Cross
