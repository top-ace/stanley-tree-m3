module
public import StanleyM3.Many.Signal

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {Y Y' V U U' : Fin m → T} {M D R₀ : T}
open Moments

theorem common_scale (h : ∀ i, A i*U i=D) (h' : ∀ i, A' i*U' i=D)
    (hu : ∀ i,(A i).coeff 0≠0) (hc : Van n (A i-A' j)) : Van n (U i-U' j) := by
  apply Van.cancel_unit (p:=A i) _ (hu i)
  rw [mul_sub,h,← h' j,← sub_mul]
  exact hc.symm.right _

theorem scale_diff {E : Fin m → T} (k : ℕ) (h : Van (k+1) (U i-U j)) :
    Van (k+1) (renorm U E i-renorm U E j-U i*(E i-E j)) := by
  rw [renorm,renorm,show U i*E i-U j*E j-U i*(E i-E j)=(U i-U j)*E j by ring]
  exact h.right _

theorem scale_order {E : Fin m → T} (h : Van (k+1) (U i-U j))
    (he : X^k ∣ E i-E j ∧ (E i-E j).coeff k≠0) (hu : (U i).coeff 0≠0) :
    Van k (renorm U E i-renorm U E j) ∧ (renorm U E i-renorm U E j).coeff k≠0 := by
  have hp := (Term.zero (U i)).mul (show Van k _ from he.1).term
  rw [zero_add] at hp
  have hh := hp.replace (scale_diff k h)
  exact ⟨hh.low,hh.coeff.trans_ne (mul_ne_zero hu he.2)⟩

theorem renorm_jump (U B B' : Fin m → T) (i : Fin m) :
    renorm U B i-renorm U B' i=U i*(B i-B' i) := (mul_sub ..).symm

theorem scale_back {V P : T} (hp : P.coeff 0≠0) {α : ℚ} (h : Term k (P*V) α)
    (hα : α≠0) : Van k V ∧ V.coeff k≠0 := by
  have hv := h.low.cancel_unit hp
  refine ⟨hv,right_ne_zero_of_mul ((coeff_low_mul hv (q:=P)).symm.trans_ne (h.coeff.trans_ne hα))⟩

theorem both_scaled {x y u v : T} (hv : v.coeff 0≠0)
    (h : Van k x) (he : Van n (u-v)) (hh : Van (n+k) (u*x+v*y)) : Van (n+k) (x+y) := by
  apply Van.cancel_unit (p:=v) _ hv
  rw [show v*(x+y)=(u*x+v*y)-(u-v)*x by ring]
  exact hh.sub (he.mul h)


theorem Sheet.deny (q : Sheet d e u A A' E B B' Z J ρ)
    (hu : ∀ i, (U i).coeff 0≠0) (hc : ∀ i j, Van d (U i-U j))
    (ht : RangeTest (renorm U E) (renorm U B) (renorm U B') u (m*(d-u)+u)) :
    False := by
  have hh (i j : Fin m) (h : i≠j) := scale_order
    ((hc i j).down (q.between i j h).2) (q.e_order i j h) (hu i)
  have hw : Wide (renorm U E) (renorm U B) (renorm U B') ρ d e u := by
    refine ⟨q.size,q.pos.trans_le q.low,q.wide,q.low,fun i j _ => q.symm i j,
      q.between,q.achieved,fun i j h => (hh i j h).1,fun i j h => (hh i j h).2,ht,?_⟩
    obtain ⟨i,k,t,_,hk,hd,hne⟩ := q.get_term
    have h := (Term.zero (U i)).mul hd
    rw [zero_add,← renorm_jump] at h
    exact ⟨i,k,_,hk,h,mul_ne_zero (hu _) hne⟩
  obtain ⟨i,j,k,t,hij,hk,hv,he,hr⟩ := hw.opposite
  rw [renorm_jump] at hv
  rw [renorm_jump,renorm_jump] at hr
  have ⟨h₀,h₁⟩ := scale_back (hu i) hv he
  exact q.rejoin hij hk h₁ h₀.term (both_scaled (hu j) h₀
    ((hc _ _).down (q.between i j hij).2) hr)

end StanleyM3.Many
