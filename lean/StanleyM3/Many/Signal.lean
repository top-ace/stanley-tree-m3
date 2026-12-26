module
public import StanleyM3.Many.Locate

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

theorem Basis.live : ∃ i,value (delta y' z') i ≠ 0 := by
  obtain ⟨i,k,t,hk,hd,ht⟩ := w.active
  obtain ⟨f,n,hg⟩ := w.grid hd ht hk
  by_contra! hall
  have hc : 0<c := by
    have ⟨hl,hh⟩ := w.diag_first hd ht
    have hs := w.short
    by_contra! he
    rw [show c+k-u=0 by omega] at hh
    exact mul_ne_zero w.unit ht (hh.coeff.symm.trans (hall i))
  obtain ⟨s,hs⟩ := hg.constant hall
  obtain ⟨a,b,hab,hv⟩ := w.fixed
  rw [w.rotated] at hv
  have h₀ := (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ X_ne_zero)
  have hz : s=0 := by rw [← hs a b hab,slope,h₀,coeff_zero,zero_div]
  suffices h₁ : fits p q (c-1) u x y z ρ by have := w.least _ h₁;omega
  intro i j h
  have h₂ := hg.atY h
  have h₃ := (div_eq_iff (hg.neX h)).mp (hs i j h)
  rw [hz,zero_mul] at h₃
  have h₄ := (h₂.step h₃).scale (2*u)
  have hh := (w.within _ _ h).1
  rw [← w.rotated,show 2*u+(ρ i j-u+1)=1+(ρ i j+u) by omega] at h₄
  apply Van.unscale (k:=1)
  rw [rotate,rotate,mul_sub,← mul_assoc,← mul_assoc,← pow_add,
    show 1+(c-1)=c by omega]
  exact h₄

theorem Basis.promote (hi : value (delta y' z') i ≠ 0) :
    ∃ j,i≠j ∧ Van (ρ i j-u+d) ((y' i-z' i)+(y' j-z' j)) := by
  let r := fun i j => ρ i j-u
  let f := localSum r i
  have hs : f+d ≤ m*(d-u)+u := w.bound i
  have h₀ : Term 0 (y' i-z' i) (value (delta y' z') i) := Term.zero _
  have h₁ : matchedPowers x' y' z' (0+localSum r i+d) := by
    intro a b k hk
    rw [zero_add]
    exact (w.tests a b k hk).down hs
  have hg := w.points.grid h₀ hi (by have := w.width;omega : 0<d) h₁
  obtain ⟨j,hj,hh⟩ := hg.opposite hi
  rw [add_comm d] at hh
  exact ⟨j,hj,hh⟩

theorem Basis.raw_signal (hi : value (delta y' z') i ≠ 0) :
    ∃ k t, k≤e ∧ Term k (y i-z i) t ∧ t≠0 ∧ c+k=u := by
  have hn : y i-z i ≠ 0 := by
    intro he
    have h := w.diag i
    rw [he,mul_zero] at h
    have hv := (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ X_ne_zero)
    exact hi (by rw [value,delta,hv,coeff_zero])
  obtain ⟨k,t,hd,ht⟩ := first_term hn
  obtain ⟨hl,hh⟩ := w.diag_first hd ht
  have hk : c+k=u := by
    by_contra! h
    exact hi (hh.low.at_zero (show 0 < c+k-u by omega))
  obtain ⟨b,l,t₀,h₀,h₁,h₂⟩ := w.active
  have := (w.diag_first h₁ h₂).1
  exact ⟨k,t,by omega,hd,ht,hk⟩


omit w in
theorem Wide.opposite (h : Wide x y z ρ d e u) :
    ∃ i j k t, i≠j ∧ k≤e ∧ Term k (y i-z i) t ∧ t≠0 ∧
      Van (ρ i j+1+k) ((y i-z i)+(y j-z j)) := by
  obtain ⟨p,q,c,hp⟩ := h.pivot
  obtain ⟨x',y',z',w⟩ := hp.basis
  obtain ⟨i,hi⟩ := w.live
  obtain ⟨k,t,hk,hd,ht,hc⟩ := w.raw_signal hi
  obtain ⟨j,hj,hv⟩ := w.promote hi
  have hh := hv.scale (2*u)
  rw [mul_add,← w.diag,← w.diag,← mul_add,mul_assoc] at hh
  refine ⟨i,j,k,t,hj,hk,hd,ht,?_⟩
  apply w.close.term.cancel w.unit
  apply Van.unscale (k:=c)
  exact hh.down (by have := (h.within _ _ hj).1;have := h.width;omega)

end StanleyM3.Many
