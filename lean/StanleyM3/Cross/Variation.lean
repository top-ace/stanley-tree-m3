module
public import StanleyM3.Cross.ExactKernel

/-! Existence of the next varying position, including the case in
which its distance is capped by the first diagonal order. -/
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
variable {e δ : ℕ} {W : Fin m → RTree} {P : Fin m → List RTree} {z z' : RTree} {t : Fin m}
variable (q : Record a m s c k w H J d e l h u v x y W P)
variable (p₀ : Reach a m s c k w H J d e δ l h u v x y W P)

theorem Opening.diag_nonzero (g : Opening a m s c k w H l h u v x y) (i : Fin m) :
    layer ((x i).P-(y i).P) (orders x y i) ≠ 0 := by
  have hv := (g.diagonal i).2
  have hh := (g.order_bounds i).2
  rw [deltaQ,layer_sub,truncate_Q _ _ (by rw [g.left_order];omega),
    truncate_Q _ _ (by rw [g.right_order];omega),← layer_sub] at hv
  exact hv

theorem Reach.threshold (g : Reach a m s c k w H J d e δ l h u v x y W P)
    (hg : ∀ i,SameThrough (lower (x i) J) (lower (y i) J) δ)
    (he : ∃ i, J+δ=orders x y i)
    (hc : Controlled a k (a-J-δ) n x y) : w-n ≤ J+δ+(m-2)*k := by
  let U (i) := slope (a-J-δ) (x i) - slope (a-J-δ) (y i)
  have hp (i) : Pure (J+δ) (U i) := by unfold U;rw [g.matched i (hg i)];exact layer_pure _ _
  obtain ⟨i,hi⟩ := he
  have hn : U i ≠ 0 := by unfold U;rw [g.matched i (hg i),hi];exact g.diag_nonzero i
  exact g.orthogonal_bound ⟨i,hn⟩ hp (hc.jump_dual g.toOpening)

include p₀

theorem Reach.force (hc : Known l h J δ) (he : ∃ i,J+δ=orders x y i) : False := by
  have hb := p₀.threshold (fun i => hc _ (p₀.left_mem i) _ (p₀.right_mem i)) he (p₀.control hc)
  have hh := p₀.room_J
  have h₀ := p₀.endpoint
  have h₁ := p₀.three
  have h₂ := p₀.short.trans_lt p₀.height
  have h₃ := p₀.width
  have h₄ := Nat.mul_le_mul_left (m-2) (show k ≤ J+(H-e) by omega)
  have h₅ : (m-2)*(J+(H-e))+(J+(H-e))=(m-1)*(J+(H-e)) := by
    rw [← Nat.succ_mul,show (m-2).succ=m-1 by omega]
  omega

theorem Reach.initial_change (hc : ¬Known l h J δ) :
    ∃ n, Reach a m s c k w H J d e n l h u v x y W P ∧ Change l h J n := by
  have he : ∃ j, j ≤ δ ∧ 0 < j ∧ ¬Common (l+h) (fun z => code (lower z J) j) := by
    by_contra! hall
    apply hc
    intro z hz z' hz'
    apply (sameThrough_iff ((p₀.below_order hz).trans (p₀.below_order hz').symm)).mpr
    intro j hj hp
    exact hall j hj hp z hz z' hz'
  let j := Nat.find he
  obtain ⟨hj,hp,hn⟩ := Nat.find_spec he
  change j ≤ δ at hj
  change 0 < j at hp
  have hh := p₀.smaller_reach hp hj
  have hv (z) (hz : z ∈ l+h) : Present (lower z J) j := by
    by_contra hd
    have h₀ (y) (hy : y ∈ l+h) : ¬Present (lower y J) j := mt (hh.present_same hy hz).mp hd
    apply hn
    intro u hu v hv
    exact code_eq_iff.mpr ⟨iff_of_false (h₀ _ hu) (h₀ _ hv),fun h => (h₀ _ hu h).elim⟩
  refine ⟨j,hh,hp,?_,hv,?_⟩
  · intro z hz z' hz'
    apply (sameThrough_iff ((p₀.below_order hz).trans (p₀.below_order hz').symm)).mpr
    intro i hi hp'
    apply (show Common (l+h) (fun z => code (lower z J) i) by
      by_contra ha
      exact Nat.find_min he (show i < j by omega) ⟨by omega,hp',ha⟩) z hz z' hz'
  intro heq
  exact hn (fun z hz z' hz' => code_eq_iff.mpr
    ⟨iff_of_true (hv z hz) (hv z' hz'),fun _ => heq z hz z' hz'⟩)

omit p₀
include q

theorem Record.next_change :
    ∃ δ, Reach a m s c k w H J d e δ l h u v x y W P ∧ Change l h J δ := by
  by_cases h₁ : Next q
  · exact (q.at_end h₁).initial_change (fun h => q.needed h₁ h)
  unfold Next at h₁
  push Not at h₁
  obtain ⟨i,hi⟩ := h₁
  obtain ⟨t,_,ht⟩ := exists_min_image univ (orders x y) ⟨i,mem_univ _⟩
  have hm := ht i (mem_univ _)
  have hp := q.high_diag t
  have hr : Reach a m s c k w H J d e (orders x y t-J) l h u v x y W P :=
    ⟨q,by omega,by omega,fun j => by have := ht j (mem_univ _);omega⟩
  exact hr.initial_change (fun h => hr.force h ⟨t,by omega⟩)

end StanleyM3.Cross
