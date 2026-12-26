module
public import StanleyM3.Cross.EdgeHeight

/-! Two derivatives of a product with a common leading ratio on
selected factors. Inert factors contribute no scaled derivative. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

variable {a k w g n m h r s : ℕ} {A B F G : R}

def series (a k : ℕ) (F : R) := cost (freePrice a k) F

def paid (a k g : ℕ) (F : R) := X^g * series a k F

theorem paid_prod (a k g h : ℕ) (F G : R) :
    paid a k (g+h) (F*G) = paid a k g F * paid a k h G := by
  simp only [paid,series,map_mul,pow_add]
  ring

theorem paid_add (a k g : ℕ) (F G : R) :
    paid a k g (F+G) = paid a k g F + paid a k g G := by
  simp [paid,series,mul_add]

theorem paid_zero (a k : ℕ) (F : R) : paid a k 0 F = series a k F := by simp [paid]

def jet1 (a k g r : ℕ) (F : R) := paid a k g (pderiv r F)
def jet2 (a k g r : ℕ) (F : R) := paid a k (g+g) (pderiv r (pderiv r F))

theorem first_prod (a k g r : ℕ) (F G : R) :
    jet1 a k g r (F*G) = jet1 a k g r F * series a k G + series a k F * jet1 a k g r G := by
  simp only [jet1,paid,series,pderiv_mul,map_add,map_mul]
  ring

theorem second_prod (a k g r : ℕ) (F G : R) :
    jet2 a k g r (F*G) = jet2 a k g r F * series a k G +
      jet1 a k g r F * jet1 a k g r G +
      (jet1 a k g r F * jet1 a k g r G + series a k F * jet2 a k g r G) := by
  simp only [jet2,jet1,paid,series,pderiv_mul,map_add,map_mul,pow_add]
  ring

def RatioJet (a k g r : ℕ) (A B F : R) (w m : ℕ) :=
  ∃ u v z : R, At (series a k F) w u ∧ At (jet1 a k g r F) w v ∧ At (jet2 a k g r F) w z ∧
    A*v=m*B*u ∧ A^2*z=m*((m:R)-1)*B^2*u

theorem RatioJet.mul (hf : RatioJet a k g r A B F w m) (hg : RatioJet a k g r A B G n h) :
    RatioJet a k g r A B (F*G) (w+n) (m+h) := by
  obtain ⟨u,v,z,hu,hv,hz,h₁,h₂⟩ := hf
  obtain ⟨U,V,Z,hU,hV,hZ,h₃,h₄⟩ := hg
  refine ⟨u*U,v*U+u*V,z*U+v*V+(v*V+u*Z),?_,?_,?_,?_,?_⟩
  · rw [show series a k (F*G)=series a k F*series a k G by simp [series]]
    exact hu.mul hU
  · rw [first_prod];exact (hv.mul hU).add (hu.mul hV)
  · rw [second_prod];exact ((hz.mul hU).add (hv.mul hV)).add ((hv.mul hV).add (hu.mul hZ))
  · push_cast;linear_combination U*h₁+u*h₃
  push_cast
  linear_combination U*h₂ + u*h₄ + 2*A*V*h₁ + 2*m*B*u*h₃

theorem jet_one (a k g r : ℕ) (A B : R) : RatioJet a k g r A B 1 0 0 := by
  refine ⟨1,0,0,?_,?_,?_,by simp,by simp⟩
  · simp [series];exact ⟨by simp,by simp⟩
  · simp [jet1,paid,series];exact ⟨dvd_zero _,coeff_zero _⟩
  simp [jet2,paid,series];exact ⟨dvd_zero _,coeff_zero _⟩

theorem jet_product {ι : Type} {S : Finset ι} {f : ι → R} {d j : ι → ℕ}
    (h : ∀ i ∈ S,RatioJet a k g r A B (f i) (d i) (j i)) :
    RatioJet a k g r A B (∏ i ∈ S,f i) (∑ i ∈ S,d i) (∑ i ∈ S,j i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp;exact jet_one ..
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end StanleyM3.Cross
