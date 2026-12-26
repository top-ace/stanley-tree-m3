module
public import StanleyM3.Cross.Loss

/-! The possible equality at the new endpoint. A homogeneous diagonal
vector forces every row to attain that same order. -/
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

variable {g : ℕ} {t : Fin m}

def shiftDelta (a j : ℕ) (x y : Fin m → RTree) (i : Fin m) :=
  slope (a-j) (x i)-slope (a-j) (y i)

structure Edge (a m s c k w H j g : ℕ) (l h u v : Multiset RTree)
    (x y : Fin m → RTree) : Prop extends Opening a m s c k w H l h u v x y where
  later : k < j
  half_j : 2*j<a
  advance : 0<g
  reduce : g<H
  long : ∀ i,j ≤ orders x y i
  touch : ∃ i, j = orders x y i
  move : Controlled a k (a-j) g x y
  contact : ∀ i b : Fin m, i≠b →
    Starts (heights k x i b-g) (slope (a-j) (x i)-slope (a-j) (x b))
  value : ∀ i, shiftDelta a j x y i = layer ((x i).P-(y i).P) j

theorem Dual.isolate {L U : Fin m → R} (h : Dual n L U)
    (hb : U b=0) (i : Fin m) :
    Agree n (U i*∏ j ∈ (univ.erase i).erase b,(L i-L j)) 0 := by
  simpa using h.project (b:=b) (t:=b) (i:=i) hb hb

theorem Dual.isolate_full {t' : ℕ} {L U : Fin m → R} (h : Dual n L U)
    (hb : U b=0) (hi : i ≠ b) (hv : Starts t' (L i-L b)) :
    Agree (n+t') (U i*nodal L i) 0 := by
  have hh := (h.isolate hb i).vanish_mul hv.1
  rw [nodal,← prod_erase_mul _ _ (mem_erase.mpr ⟨hi.symm,mem_univ _⟩ : b ∈ univ.erase i),
    ← mul_assoc]
  exact hh

variable (q : Edge a m s c k w H j g l h u v x y)
include q

theorem Edge.derivative : Dual (w-g) (top a k x) (shiftDelta a j x y) :=
  q.move.jump_dual q.toOpening

theorem Edge.shift_pure (i : Fin m) : Pure j (shiftDelta a j x y i) := by
  rw [q.value];exact layer_pure _ _

theorem Edge.at_touch (hi : j=orders x y i) : Starts j (shiftDelta a j x y i) :=
  ⟨(Pairing.weight_pure (q.shift_pure i)).low,by
    rw [layer_self (q.shift_pure i),q.value,hi];exact q.diag_nonzero i⟩

theorem Edge.shift_ne (b : Fin m) : shiftDelta a j x y b ≠ 0 := by
  intro he
  obtain ⟨i,hi⟩ := q.touch
  have hs := q.at_touch hi
  have hn : i ≠ b := by rintro rfl;exact hs.ne he
  have ht := q.derivative.isolate_full he hn (q.top_contact hn)
  have h₀ : Starts w (shiftDelta a j x y i * nodal (top a k x) i) := by
    have hh := finset_starts (univ.erase i) (f:=fun t => top a k x i-top a k x t)
      (d:=heights k x i) (fun t ht => q.top_contact (mem_erase.mp ht).1.symm)
    rw [← q.weights i,← show j=rho (x i) (y i) from hi]
    exact hs.mul hh
  have hl := q.reduce.trans_le (q.between hn).1
  exact h₀.2 (layers_agree ht (by omega))

theorem Edge.equal_order (i : Fin m) : j=orders x y i := by
  by_contra hn
  exact q.shift_ne i ((q.value i).trans (layers_agree (agree_sub.mpr (q.diagonal_low i))
    (lt_of_le_of_ne (q.long i) hn)))

theorem Edge.threshold : w-g ≤ j+(m-2)*k := by
  obtain ⟨i,_⟩ := q.touch
  exact q.orthogonal_bound ⟨i,q.shift_ne i⟩ q.shift_pure q.derivative

end StanleyM3.Cross
