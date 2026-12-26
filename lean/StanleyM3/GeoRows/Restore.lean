module
public import StanleyM3.GeoRows.RestoreLayer

/-! The distinct-residue step of rigidity.  At order n the low
moments force a polynomial of degree at most n/u on the label column.
Lifting it successively constructs a common integral polynomial for L
to every requested finite precision. -/
@[expose] public section
noncomputable section
namespace StanleyM3.GeoRows.Restore
open Polynomial Finset Many
open scoped Classical
variable {m n u r s : ℕ} {L Z J : Fin m → T} {γ : Fin m → ℚ} {Q U : T}

theorem approximate (hu : 0<u)
    (hγ : Function.Injective γ) (hQ : Q.coeff 0=0)
    (hL : ∀ i, Van u (L i) ∧ (L i).coeff u=γ i)
    (hZ : ∀ i, Z i=U+L i-Q*(X^u*C (γ i))) (hJ : ∀ i, Van s (J i))
    (hα : ∀ r, r+1<m → (∑ i,J i*C (γ i)^r)=0)
    (hM : ∀ r, r+1<m → Van (s+(m-1)*u+1) (∑ i,Z i*J i*L i^r))
    (hU : U.coeff 0≠0) (hj : ∃ i,(J i).coeff s≠0)
    (hn : u+1≤n) :
    ∃ P : T[X], ∀ i, Van n (L i-P.eval (label u (γ i))) := by
  obtain ⟨c,hc,he⟩ := weights hγ hα hj
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨X,fun i => ?_⟩
    rw [eval_X]
    exact ((hL i).1.sub (label_term u (γ i)).low).step
      (by rw [coeff_sub,(label_term u (γ i)).coeff,(hL i).2,sub_self])
  | succ n hn ih =>
    obtain ⟨P,hP⟩ := ih
    let H (i : Fin m) := (L i-P.eval (label u (γ i))).coeff n
    have hh (r : ℕ) (hr : r+n/u+1<m) :
        ∑ i, Moments.alpha γ i*H i*γ i^r=0 := by
      apply mul_left_cancel₀ hc
      rw [mul_zero,mul_sum]
      refine Eq.trans (sum_congr rfl ?_) (layer_moment hu hn hQ hL hZ hJ hα hM hU hP hr)
      intro i _
      rw [he i];unfold H;ring
    obtain ⟨R,hR,hr⟩ := Moments.poly_of_low_moments hγ hh
    refine ⟨P+lift u n R,fun i => ?_⟩
    rw [eval_add,eval_lift hu hR,hr,← sub_sub]
    exact ((hP i).sub (label_term n (H i)).low).step
      (by rw [coeff_sub,(label_term n (H i)).coeff];exact sub_self _)

theorem pow_close {A B : T} (h : Van n (A-B)) (r : ℕ) : Van n (A^r-B^r) := by
  induction r with
  | zero => rw [pow_zero,pow_zero,sub_self];exact .zero _
  | succ r ih => rw [pow_succ,pow_succ];exact ih.combine h

theorem recover (hJ : ∀ i, Van s (J i))
    (hα : ∀ r, r+1<m → (∑ i,J i*C (γ i)^r)=0)
    {P : T[X]} (hP : ∀ i, Van ((m-1)*u) (L i-P.eval (label u (γ i)))) (r : ℕ) :
    Van (s+(m-1)*u) (∑ i,J i*(X^u*C (γ i))*L i^r) := by
  have he := weighted hJ hα u (X*P^r)
  have hv : Van (s+(m-1)*u) ((∑ i,J i*(X^u*C (γ i))*L i^r)-
      ∑ i, J i * (X*P^r).eval (label u (γ i))) := by
    apply Van.equal
    intro i _
    rw [eval_mul,eval_X,eval_pow,← mul_assoc (J i) (label _ _),label,← mul_sub]
    exact ((hJ i).right _).mul (pow_close (hP i) r)
  simpa only [sub_add_cancel] using hv.add he

end StanleyM3.GeoRows.Restore

namespace StanleyM3.GeoRows
open Polynomial Finset Many
variable {m u s : ℕ} {L Z J : Fin m → T} {γ : Fin m → ℚ} {Q U : T}

theorem restore (hm : 4≤m) (hu : 0<u)
    (hγ : Function.Injective γ) (hQ : Q.coeff 0=0)
    (hL : ∀ i, Van u (L i) ∧ (L i).coeff u=γ i)
    (hZ : ∀ i, Z i=U+L i-Q*(X^u*C (γ i))) (hJ : ∀ i, Van s (J i))
    (hα : ∀ r, r+1<m → (∑ i,J i*C (γ i)^r)=0)
    (hM : ∀ r, r+1<m → Van (s+(m-1)*u+1) (∑ i,Z i*J i*L i^r))
    (hU : U.coeff 0≠0) (hj : ∃ i,(J i).coeff s≠0) :
    ∀ r, r+1<m → Van (s+(m-1)*u) (∑ i,J i*(X^u*C (γ i))*L i^r) := by
  have hb := Nat.mul_le_mul_right u (show 2≤m-1 by omega)
  obtain ⟨P,hP⟩ := Restore.approximate hu hγ hQ hL hZ hJ hα hM hU hj
    (by omega : u+1≤(m-1)*u)
  exact fun r _ => Restore.recover hJ hα hP r

end StanleyM3.GeoRows
