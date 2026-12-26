module
public import StanleyM3.Many.WindowGrid

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w w' : T}
open Moments

variable {α β γ : ℚ}
variable {x' y' z' : Fin m → T} {a b : T}
  (q : Window x y z ρ u n)
include q

theorem Window.opposite (hi : (y i-z i).coeff u ≠ 0) :
    ∃ j, i ≠ j ∧ Van (ρ i j+n) ((y i-z i)+(y j-z j)) := by
  obtain ⟨a,b,x',y',z',hx,hy,hz⟩ := q.coordinates
  obtain ⟨f,p⟩ := q.grid hx hy hz
  rw [rescale_diff hy hz,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self] at hi
  obtain ⟨j,hj,hh⟩ := p.opposite (i:=i) hi
  refine ⟨j,hj,?_⟩
  rw [rescale_diff hy hz,rescale_diff hy hz,← mul_add]
  have hv := hh.scale u
  rw [add_comm n,← add_assoc,Nat.add_sub_of_le (q.between i j hj)] at hv
  exact hv

theorem Window.aligned (h : ∀ i,(y i-z i).coeff u = 0) :
    ∃ c : ℚ, ∀ i j, i ≠ j →
      (y i-z j).coeff (ρ i j)=c*(x i-x j).coeff (ρ i j) := by
  obtain ⟨a,b,x',y',z',hx,hy,hz⟩ := q.coordinates
  obtain ⟨f,p⟩ := q.grid hx hy hz
  obtain ⟨c,hc⟩ := p.constant (fun i => by
    have hi := h i
    rw [rescale_diff hy hz,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self] at hi
    exact hi)
  refine ⟨c,fun i j he => ?_⟩
  rw [rescale_diff hy hz,rescale_diff hx hx,coeff_X_pow_mul',coeff_X_pow_mul',
    ite_eq_left (q.between i j he),ite_eq_left (q.between i j he)]
  exact (div_eq_iff (p.neX he)).mp (hc i j he)

theorem Window.improve (h : ∀ i j, Van (u+1) (y i-z j))
    (hi : i ≠ j) : Van (ρ i j+1) (y i-z j) := by
  obtain ⟨c,hc⟩ := q.aligned (fun i => (h i i).at_zero (Nat.lt_succ_self _))
  obtain ⟨a,b,hab,he⟩ := q.attained
  have hv := hc a b hab
  rw [(h a b).at_zero (by omega)] at hv
  have hh := (mul_eq_zero.mp hv.symm).resolve_right (q.sharp _ _ hab)
  exact (q.yz _ _ hi).step (by rw [hc i j hi,hh,zero_mul])

end StanleyM3.Many
