module
public import StanleyM3.Many.Recover

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
open RTree M3
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
variable {F G : R} {τ : ℕ → ℚ} {σ : ℕ → T} {t : RTree}
variable {s L j : ℕ} {x y : Fin m → RTree} {l h v v' : Multiset RTree}

structure Marks (a r b : ℕ) : Prop where
  small : b<r
  middle : r<a
  high : a<2*b

def perturb (σ : ℕ → T) (a r b : ℕ) (w z v : T) (i : ℕ) :=
  σ i + if i=a then w else if i=r then z else if i=b then v else 0

theorem perturb_fixed (σ : ℕ → T) (w z v : T) (ha : pderiv a F=0)
    (hr : pderiv r F=0) (hb : pderiv b F=0) :
    assess (perturb σ a r b w z v) F = assess σ F := by
  apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
  intro i hi _
  have h₁ : i≠a := fun e => avoids ha (e ▸ hi)
  have h₂ : i≠r := fun e => avoids hr (e ▸ hi)
  have h₃ : i≠b := fun e => avoids hb (e ▸ hi)
  simp [perturb,h₁,h₂,h₃]

theorem slope_off (ht : t.order=a) (hn : a-r < b) :
    pderiv b (M3.slope r t)=0 := Connected.pderiv_of_degree
      ((slope_bound ht r).trans_lt hn)

theorem Marks.form (h : Marks a r b) (ht : t.order=a) (σ : ℕ → T) (w z v : T) :
    assess (perturb σ a r b w z v) t.Q =
      w + assess σ t.Q + z * assess σ (M3.slope r t) + v * assess σ (M3.slope b t) := by
  have ⟨hb,hr,h₂⟩ := h
  have hv := perturb_fixed σ w z v
    (slope_off ht (r:=r) (b:=a) (by omega)) (slope_off ht (b:=r) (by omega))
      (slope_off ht (b:=b) (by omega))
  have hv' := perturb_fixed σ w z v
    (slope_off ht (r:=b) (b:=a) (by omega)) (slope_off ht (b:=r) (by omega))
      (slope_off ht (b:=b) (by omega))
  let G := t.Q - p a - p r*M3.slope r t - p b*M3.slope b t
  have h₀ : pderiv a G=0 := by
    simp only [G,map_sub,pderiv_mul,top_deriv ht,slope_off ht (r:=r) (b:=a) (by omega),
      slope_off ht (r:=b) (b:=a) (by omega),p,pderiv_X_self,pderiv_X_of_ne hr.ne,
      pderiv_X_of_ne (by omega : b≠a)]
    ring
  have h₁ : pderiv r G=0 := by
    simp only [G,map_sub,pderiv_mul,slope_off ht (r:=r) (b:=r) (by omega),
      slope_off ht (r:=b) (b:=r) (by omega),p,pderiv_X_self,pderiv_X_of_ne hr.ne',
      pderiv_X_of_ne hb.ne]
    unfold M3.slope;ring
  have h₃ : pderiv b G=0 := by
    simp only [G,map_sub,pderiv_mul,slope_off ht (r:=r) (b:=b) (by omega),
      slope_off ht (r:=b) (b:=b) (by omega),p,pderiv_X_self,pderiv_X_of_ne hb.ne',
      pderiv_X_of_ne (by omega : a≠b)]
    unfold M3.slope;ring
  have he := perturb_fixed σ w z v h₀ h₁ h₃
  simp only [G,map_sub,map_mul,hv,hv',assess_p] at he
  simp only [perturb,ite_true,ite_eq_right hr.ne,ite_eq_right hb.ne,
    ite_eq_right (by omega : b≠a)] at he
  linear_combination he

end StanleyM3.Many
