module
public import StanleyM3.Many.Delay

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
open RTree M3 StanleyM3.Path
open Cross (Mismatch heights orders underneath)
variable {s w H J δ : ℕ} {l h v v' : Multiset RTree}
variable {x y W : Fin m → RTree} {P : Fin m → List RTree} {τ : ℕ → ℚ} {t : RTree}
variable (q : Mismatch a m s c k w H J d e δ l h v v' x y W P)
include q

theorem delayed_room (hJ : k<J) :
    (m-1)*(a-J)+(m*d+(m-1)*e) ≤ (m-1)*a+s+1+e := by
  have ⟨_,hh⟩ := q.history.resolve_left (fun h => hJ.ne h.1.symm)
  have hm := q.three
  have hd := q.width
  have he := q.height
  have h₁ := Nat.mul_le_mul_left (m-2) (show e≤d by omega)
  have h₂ : (m-2)*e+e=(m-1)*e := by rw [← Nat.succ_mul,show (m-2).succ=m-1 by omega]
  have h₃ : m*d+(m-2)*d=(m-1)*(d+d) := by
    rw [← Nat.add_mul,Nat.mul_add,← Nat.add_mul,show m+(m-2)=(m-1)+(m-1) by omega]
  have h₄ := Nat.mul_le_mul_left (m-1) (show d+d≤J by omega)
  have h₅ : (m-1)*(a-J)+(m-1)*J=(m-1)*a := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by have := q.half_J;omega)]
  omega

/-- The delayed mismatch uses only the original variables, evaluated at
one rational point preserving the required leading terms. -/
theorem late (hm : 4 ≤ m) (hJ : k<J) : False := by
  obtain ⟨τ,hτ⟩ := select_sheet q hm
  have hc := chart q hm
  unfold ChartSheet at hτ
  have hd (i : Fin m) : Van (m*d) (Arow τ x i-Arow τ y i) :=
    (diag_low q τ i).down ((Nat.mul_le_mul_left m q.width).trans
      (by have := delayed_diag q hJ i;omega))
  have hu (x : Fin m → RTree) (i : Fin m) := (raw_unit τ x i).trans_ne one_ne_zero
  apply hτ.high_test (hu x) (hu y) hd
  have hh : ∀ z, Van (m*d+(m-1)*e) (fullAt τ (a-J) (a-J-δ) x y 0 z 0) := by
    let i : Fin m := ⟨0,by omega⟩
    intro z
    have hv := hc.one τ i (Nat.zero_le _) (hτ.pure_row i (hd i)) 0 z
    rwa [pow_zero,one_mul] at hv
  intro p v hp j hj
  exact hc.raw_coeff τ hh (delayed_room q hJ) p v hp hj

end StanleyM3.Many
