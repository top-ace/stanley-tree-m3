module
public import StanleyM3.Conic.Transfer

/-! Lemma coniclift.  Any row with a unit weight has an opposite row,
to order n plus the full order of contact of the two nodes. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Conic
open Finset Polynomial Many
open scoped Classical
variable {m n k p q r f N Δ : ℕ} {i j : Fin m}

open Filter
variable {x d : Fin m → O} {W Q V : O[X]}


theorem opposite_at (hm : 4≤m) (hn : 0<n)
    (hx : Function.Injective x)
    (hvar : ∃ i j, PowerSeries.coeff 0 (x i) ≠ PowerSeries.coeff 0 (x j))
    (hi : PowerSeries.coeff 0 (d i)≠0)
    (hall : ∀ k,PowerSeries.X^Δ ∣ ∑ i,d i*x i^k)
    (hlow : ∀ k,k+1<m → PowerSeries.X^(Δ+n) ∣ ∑ i,d i*x i^k)
    (hfront : PowerSeries.coeff Δ (∑ i,d i*x i^(m-1))≠0)
    (hW : ∀ i,W.eval (x i)=d i^2)
    (hQ : Q.natDegree≤2) (hV : W=Q+C (PowerSeries.X^n)*V) :
    ∃ j,i≠j ∧ PowerSeries.X^(contact x i j+n) ∣ d i+d j := by
  let M := (univ : Finset (Fin m × Fin m)).sup (fun v => contact x v.1 v.2)
  let N := Δ+n+M+1
  have hp : Δ+n≤N := by unfold N;omega
  have hc : ∀ i j,contact x i j+n<N := by
    intro a b
    have h : contact x a b≤M :=
      le_sup (f:=fun v : Fin m × Fin m => contact x v.1 v.2) (mem_univ (a,b))
    unfold N
    omega
  have hu := (represents_jet N (d i)).coeff (by omega : 0<N)
  have hv := (read_moment x d N (m-1)).coeff (by omega : Δ<N)
  have hb := read_bounds (mixed_moment hall hlow hW hQ hV) hp
  have hd := read_different hvar (by omega : 0<N)
  have ht := read_contacts hx d hc
  obtain ⟨t,hu',hv',hb',hd',ht'⟩ := (hu.and (hv.and (hb.and (hd.and ht)))).exists
  obtain ⟨j,hj,he⟩ := rational_opposite (i:=i) hm hn (symmetric x) hd'
    (fun a b h => (ht' a b h).1) (fun a b h => (ht' a b h).2.1) hb'
    (mt hv'.mp hfront) (mt hu'.mp hi)
  exact ⟨j,hj,(ht' i j hj).2.2.mp he⟩

theorem coniclift (hm : 4≤m) (hn : 0<n)
    (hx : Function.Injective x)
    (hvar : ∃ i j, PowerSeries.coeff 0 (x i) ≠ PowerSeries.coeff 0 (x j))
    (hu : ∃ i,PowerSeries.coeff 0 (d i)≠0)
    (hall : ∀ k,PowerSeries.X^Δ ∣ ∑ i,d i*x i^k)
    (hlow : ∀ k,k+1<m → PowerSeries.X^(Δ+n) ∣ ∑ i,d i*x i^k)
    (hfront : PowerSeries.coeff Δ (∑ i,d i*x i^(m-1))≠0)
    (hW : ∀ i,W.eval (x i)=d i^2)
    (hQ : Q.natDegree≤2) (hV : W=Q+C (PowerSeries.X^n)*V) :
    ∃ i j,i≠j ∧ PowerSeries.coeff 0 (d i)≠0 ∧
      ∃ r : ℕ,PowerSeries.X^r ∣ x i-x j ∧ PowerSeries.coeff r (x i-x j)≠0 ∧
        PowerSeries.X^(r+n) ∣ d i+d j := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj,hv⟩ := opposite_at hm hn hx hvar hi hall hlow hfront hW hQ hV
  have he := exact_contact hx hj
  exact ⟨i,j,hj,hi,_,he.1,he.2,hv⟩

end StanleyM3.Conic
