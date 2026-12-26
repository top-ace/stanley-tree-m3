module
public import StanleyM3.FiveDetails.TraceBound

/-! Room for the extension, using the tangent and the common path through k. -/
@[expose] public section
noncomputable section
namespace StanleyM3.FiveDetails
open RTree Polynomial M3 Finset
open scoped Classical
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open Pairing (label Fr emb CostLow Op)
open Shared (Data Segment)
open Gamma (Frame Matching)
open Cross (Action freePrice Dual nodal)
open HighCol (At)
variable {a m s k w q j μ e n r d N L t i : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {b z p₀ t₀ i₀ : Fin m} {g : Data a m s k l h u}
variable {A B D' E F G : R} {U V : Fin m → R} {M : Op}


theorem Variation.no_end (v₀ : Variation g x y q w q q) : False := by
  obtain ⟨b,z,hbz⟩ := v₀.indices
  have hh : CostLow (freePrice a k) (w+k) (adj a k q x y b z (core l h)) := by
    have he := (v₀.precision hbz).cost
    rw [v₀.order] at he
    exact he
  apply v₀.tangent hbz
  rw [(v₀.adjust b z).tangent_read v₀.toPoint b hh,
    agree_zero.mp (v₀.observed_low hbz) (w+k) (Nat.lt_succ_self _),map_zero]

/-- Every varying column after k has its first differing layer at least mk+1
steps earlier than the column index. -/
theorem Variation.room (v₀ : Variation g x y q w j μ) : (m-1)*k+k+1≤j-μ := by
  have he : (m-1)*k+k=m*k := by rw [← Nat.succ_mul,show (m-1).succ=m by have := g.three;omega]
  rcases v₀.dichotomy with ⟨rfl,rfl⟩|h₀
  · exact v₀.no_end.elim
  omega

variable (f : Frame g x y q w)
include f

theorem room_q : m*k+2≤q := by
  let p : Point g x y q w q := ⟨f,f.above,le_rfl⟩
  let i : Fin m := ⟨0,by have := g.three;omega⟩
  obtain ⟨μ,hμ⟩ := p.variation ⟨i,p.jump_at_q rfl i⟩
  have he : (m-1)*k+k=m*k := by rw [← Nat.succ_mul,show (m-1).succ=m by have := g.three;omega]
  have := hμ.room
  have := hμ.pos
  omega

theorem room_order : 2*m*k+3≤a := by
  have he : (m-1)*k+k=m*k := by rw [← Nat.succ_mul,show (m-1).succ=m by have := g.three;omega]
  have := room_q f
  have := f.order
  have := f.clearance g.onepair.2.1
  rw [Nat.mul_assoc]
  omega

theorem paired_until (hj : j≤m*k+1) (i : Fin m) : slopeAt a j x i=slopeAt a j y i := by
  by_cases h : j≤k
  · exact (f.matched_mark g.upper g.short h (h.trans_lt f.above) i).symm
  let p : Point g x y q w j := ⟨f,by omega,by have := room_q f;omega⟩
  by_contra hi
  obtain ⟨μ,hμ⟩ := p.variation ⟨i,sub_ne_zero.mpr hi⟩
  have he : (m-1)*k+k=m*k := by rw [← Nat.succ_mul,show (m-1).succ=m by have := g.three;omega]
  have := hμ.room
  have := hμ.pos
  omega

/-- Proposition room. The equality of the two marked columns also holds at 0. -/
theorem room : m*k+2≤q ∧ 2*m*k+3≤a ∧
    ∀ j≤m*k+1,∀ i,Path.E (x i) j=Path.E (y i) j := by
  refine ⟨room_q f,room_order f,fun j hj i => ?_⟩
  rw [Path.E_eq (g.left _ (f.memL i)),Path.E_eq (g.right _ (f.memR i))]
  exact paired_until f hj i

end StanleyM3.FiveDetails
