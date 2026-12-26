module
public import StanleyM3.Many.Basis

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w' : T}
open Moments

variable {α β γ : ℚ}
variable {x' y' z' : Fin m → T} {p q : T}
variable (w : Basis x y z x' y' z' ρ d e u c p q)
include w

theorem Basis.points : Locations x' y' z' (fun i j => ρ i j-u) := by
  have hv (i j : Fin m) (h : i≠j) : (x' i-x' j).coeff (ρ i j-u) ≠ 0 := by
    have hh := w.sharp _ _ h
    rwa [w.reduced,coeff_X_pow_mul',ite_eq_left (w.within _ _ h).1] at hh
  refine ⟨w.size,fun i j h => by rw [w.pair i j h],?_,?_,hv,?_⟩
  · obtain ⟨i,j,h,he⟩ := w.attained
    have hh := hv i j h
    rw [he,tsub_self,coeff_sub] at hh
    exact ⟨i,j,sub_ne_zero.mp hh⟩
  · intro i j h
    have hh := w.xx i j h
    rw [w.reduced] at hh
    exact Van.unscale (by rw [Nat.add_sub_of_le (w.within i j h).1];exact hh)
  intro i j h
  have hh := w.adjusted i j h
  rw [w.rotated] at hh
  exact Van.unscale (by rw [show 2*u+(ρ i j-u)=ρ i j+u by have := w.within i j h;omega]; exact hh)

theorem Basis.bound (i : Fin m) :
    localSum (fun i j => ρ i j-u) i + d ≤ m*(d-u)+u := by
  have hh : localSum (fun i j => ρ i j-u) i ≤ (m-1)*(d-u) := calc
    _ ≤ ∑ _j ∈ univ.erase i,(d-u) := sum_le_sum fun j hj =>
      Nat.sub_le_sub_right (w.within _ _ (mem_erase.mp hj).1.symm).2.le _
    _ = _ := by rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul]
  have he : (m-1)*(d-u)+(d-u)=m*(d-u) := by
    rw [← Nat.succ_mul,show (m-1).succ=m by have := i.isLt;omega]
  have := w.width
  omega

theorem Basis.diag (i : Fin m) :
    X^c*p*(y i-z i) = X^(2*u)*(y' i-z' i) := by
  rw [← w.rotated,rotate,rotate];ring

theorem Basis.diag_first (hd : Term k (y i-z i) α) (hα : α≠0) :
    u ≤ c+k ∧ Term (c+k-u) (y' i-z' i) (p.coeff u*α) := by
  have hh := (w.close.term.mul hd).scale c
  rw [← mul_assoc,w.diag] at hh
  have hl := hh.le (mul_ne_zero w.unit hα) (show Van (2*u) _ from dvd_mul_right _ _)
  refine ⟨by omega,?_⟩
  rw [show c+(u+k)=2*u+(c+k-u) by omega] at hh
  exact hh.unscale

theorem Basis.grid (hd : Term k (y i-z i) α) (hα : α≠0) (hk : k≤e) :
    ∃ f n, Grid x' y' z' (fun i j => ρ i j-u) f n := by
  let r := fun i j => ρ i j-u
  let g := c+k-u+localSum r i
  have h₀ : g < m*(d-u)+u := by
    have := w.bound i
    have := w.short
    have := w.high
    unfold g r;omega
  have hp := w.tests
  have hn : 0 < m*(d-u)+u-g := Nat.sub_pos_of_lt h₀
  have hs : matchedPowers x' y' z' (g+(m*(d-u)+u-g)) := by
    rw [Nat.add_sub_of_le h₀.le];exact hp
  exact ⟨_,_,w.points.grid (w.diag_first hd hα).2 (mul_ne_zero w.unit hα) hn hs⟩

end StanleyM3.Many
