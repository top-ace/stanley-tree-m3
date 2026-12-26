module
public import StanleyM3.GeoRows.RigidColumn
public import StanleyM3.GeoRows.Repeated

/-! In the absence of charges, the scaled residue moments of J vanish
identically by degree. After excluding repeated residues, the nodal
products then identify the first order of J. -/
@[expose] public section
noncomputable section
namespace StanleyM3.GeoRows.Rigidity
open Polynomial Finset Many
open scoped Classical
variable {m k d e u w W s r n : ℕ} {A A' E B B' Z J : Fin m → T}
variable {ρ : Fin m → Fin m → ℕ} {L x V D : Fin m → T} {b i j : Fin m}
variable {P Q U F H : T} {γ : Fin m → ℚ}


theorem label_moments (hm : 0<m) (hp : 0<e) (he : e≤u)
    (hW : (m-1)*u ≤ W) (hL : ∀ i,L i=X^u*x i)
    (hz : ∀ i,Van e (Z i-U)) (hu : U.coeff 0≠0)
    (hf : F.coeff 0=1) (hx : ∀ i,Van e (x i-C (value x i)*F))
    (hJ : ∀ i,(J i).natDegree<e)
    (ht : Tests L (fun i => Z i*J i) W 1 1) (r : ℕ) (hr : r+1<m) :
    ∑ i,J i*C (value x i)^r=0 := by
  have hb := Nat.mul_le_mul_right u (show r+1≤m-1 by omega)
  rw [Nat.succ_mul] at hb
  have hv := (ht.all r).down (by omega : r*u+e≤W)
  rw [rescale hL] at hv
  have ha : Van e (moments x (fun i => Z i*J i) r-U*F^r*(∑ i,J i*C (value x i)^r)) := by
    rw [moments,mul_sum]
    apply Van.equal
    intro i _
    convert ((hz i).combine (Restore.pow_close (hx i) r)).right (J i) using 1
    rw [mul_pow];ring
  have hh := hv.unscale.sub ha
  rw [sub_sub_cancel] at hh
  have hc : (U*F^r).coeff 0≠0 := by
    rw [← constantCoeff_apply,map_mul,map_pow,constantCoeff_apply,constantCoeff_apply,hf,
      one_pow,mul_one]
    exact hu
  apply (hh.cancel_unit hc).kill
  apply lt_of_le_of_lt _ (Nat.sub_lt hp (by decide : 0<1))
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [← map_pow]
  exact (natDegree_mul_C_le ..).trans (Nat.le_sub_one_of_lt (hJ i))

theorem exact_order (hs : s+(m-1)*u=W) (hL : ∀ i,L i=X^u*x i)
    (hinj : Function.Injective (value x)) (hu : ∀ i,(Z i).coeff 0≠0)
    (ht : Tests L (fun i => Z i*J i) W 1 1)
    (he : edge L (fun i => Z i*J i) W 1≠0) :
    (∀ i,Van s (J i)) ∧ ∃ i,(J i).coeff s≠0 := by
  have hv (i) := (individual ht hL hinj hs.le i).cancel_unit (hu i)
  refine ⟨hv,?_⟩
  by_contra! hh
  have hl (i) : Van u (L i) := by rw [hL];exact dvd_mul_right _ _
  have hb := size_lower hl (fun i => ((hv i).step (hh i)).left (Z i)) he
  omega

theorem distinct (hm : 4≤m) (hp : 0<u) (hs : s+(m-1)*u=W)
    (hL : ∀ i,L i=X^u*x i)
    (hz : ∀ i,Z i=U+L i-Q*(X^u*C (value x i)))
    (hu : ∀ i,(Z i).coeff 0≠0)
    (hvar : ∃ i j,value x i≠value x j)
    (hJ : ∀ r,r+1<m → (∑ i,J i*C (value x i)^r)=0)
    (ht : Tests L (fun i => Z i*J i) W 1 1)
    (he : edge L (fun i => Z i*J i) W 1≠0) : Function.Injective (value x) := by
  obtain ⟨hl,hh⟩ := reduced_test (by omega) hs ht he hL
  apply repeated hm hvar hu _ hJ hl hh
  refine ⟨X^u,coeff_eq_zero_of_lt_natTrailingDegree ?_,?_⟩
  · rw [natTrailingDegree_X_pow];exact hp
  intro i j hij
  rw [hz,hz,hij,hL,hL]
  ring

end StanleyM3.GeoRows.Rigidity
