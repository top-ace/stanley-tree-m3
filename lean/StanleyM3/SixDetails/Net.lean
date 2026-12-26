module
public import StanleyM3.SixDetails.NetPolynomial
public import StanleyM3.Many.Quotients

/-! Separation of the derivative, Lemma net.  A row without an
attached difference could only be a pure charge.  That would require
the charge to start before its own degree. -/
@[expose] public section
noncomputable section
namespace StanleyM3.SixDetails
open Polynomial Finset Many
open scoped Classical
variable {m k d e u w W s r n j : ℕ} {A A' E B B' Z J : Fin m → T}
variable {ρ : Fin m → Fin m → ℕ} {L V D : Fin m → T} {b i : Fin m}

open GeoRows.Rigidity (shifted_test shifted_edge)

def Exact (n : ℕ) (F : T) := Van n F ∧ F.coeff n≠0

theorem row_ne {x D : Fin m → T} (ht : Tests x D n 1 1) (he : edge x D n 1≠0)
    (i : Fin m) : D i≠0 := by
  intro h
  have hv := (ht.node (by decide) i).coeff.trans_ne he
  rw [den,h,zero_mul,coeff_zero] at hv
  exact hv rfl

variable (q : Network k d e u w W A A' E B B' Z J ρ)
include q

theorem row_weight {Y Y' : Fin m → T} (ht : Tests E (delta Y Y') n 1 1)
    (he : edge E (delta Y Y') n 1≠0) (hi : Exact s (Y i-Y' i)) :
    s+localSum ρ i=n := by
  obtain ⟨_,hd,hn⟩ := den_term (x:=E) (ρ:=ρ) (fun j h => (q.e_order i j h).1)
    (fun j h => (q.e_order i j h).2) hi.1.term hi.2
  have hh := ht.node (by decide) i
  exact le_antisymm (hh.le he hd.low) (hd.le hn hh.low)

theorem jump_nonzero (i : Fin m) : J i≠0 := by
  intro h
  have hv : B i-B' i=X^(k+e)*C ((A i-A' i).coeff (k+e)) := by
    rw [q.newmark,h,mul_zero,zero_add]
  have hd : (A i-A' i).coeff (k+e)≠0 := by
    intro he
    apply row_ne q.regularV q.headV i
    rw [delta,hv,he,map_zero,mul_zero]
  obtain ⟨n,t,hn,ht,hne,_⟩ := q.minimum hd
  have hh := ht.coeff.trans_ne hne
  rw [hv,coeff_X_pow_mul',ite_eq_right (by have := q.base;have := q.wide;omega)] at hh
  exact hh rfl

theorem jump_order (i : Fin m) :
    ∃ n, 0<n ∧ n<e ∧ Exact n (J i) ∧ Exact n (B i-B' i) ∧ n+localSum ρ i=W := by
  obtain ⟨n,t,ht,hne⟩ := first_term (jump_nonzero q i)
  have hn := lt_of_le_of_lt (le_of_not_gt fun h =>
    (ht.coeff.trans_ne hne) (coeff_eq_zero_of_natDegree_lt h)) (q.proper i)
  have hh := (Term.zero (Z i)).mul ht
  rw [zero_add] at hh
  have hv := hh.replace (q:=B i-B' i) ((show Van (d+e) _ from q.attach i).down (by omega))
  have hb : Exact n (B i-B' i) :=
    ⟨hv.low,hv.coeff.trans_ne (mul_ne_zero (q.z_unit _) hne)⟩
  have hp : Van 1 (B i-B' i) := by rw [Van,pow_one];exact q.common i i
  exact ⟨n,hv.le (mul_ne_zero (q.z_unit _) hne) hp,hn,⟨ht.low,ht.coeff.trans_ne hne⟩,hb,
    row_weight q q.regularV q.headV hb⟩

theorem net (b : Fin m) :
    (∀ i,J i≠0) ∧
    (∃ (σ : Fin m → ℕ) (i₀ : Fin m), (∀ i,σ i₀ ≤ σ i) ∧
      ∀ i, 0<σ i ∧ σ i<e ∧ Exact (σ i) (J i) ∧ Exact (σ i) (B i-B' i) ∧
        σ i+localSum ρ i=W) ∧
    (∀ i,∃ n, Exact n (A i-A' i) ∧ n+localSum ρ i=w) ∧
    Normal (fun i => E i-E b) (delta A A') w ∧
    Normal (fun i => E i-E b) (delta B B') W := by
  choose σ hσ using jump_order q
  obtain ⟨t,_,ht⟩ := exists_min_image univ σ ⟨b,mem_univ _⟩
  have hm : 0<m := by have := q.size;omega
  refine ⟨jump_nonzero q,⟨σ,t,fun i => ht i (mem_univ _),hσ⟩,?_,
    normalize hm (shifted_test q.regularD b) (shifted_edge q.regularD q.headD b),
    normalize hm (shifted_test q.regularV b) (shifted_edge q.regularV q.headV b)⟩
  intro i
  obtain ⟨n,t,hn,ht⟩ := first_term (sub_ne_zero.mpr (q.unequal i))
  have he : Exact n (A i-A' i) := ⟨hn.low,hn.coeff.trans_ne ht⟩
  exact ⟨n,he,row_weight q q.regularD q.headD he⟩

end StanleyM3.SixDetails
