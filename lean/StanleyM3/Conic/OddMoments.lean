module
public import StanleyM3.Conic.Specialize

/-! The quadratic approximation suffices for all mixed moments needed
in two projections.  Every error remains a polynomial in the node,
so it gains the full common order even after taking powers. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Conic
open Finset Polynomial Many
open scoped Classical
variable {m n k p q r f N Δ : ℕ} {i j : Fin m}

def mixed {R : Type} [CommRing R] (x d : Fin m → R) (p q : ℕ) :=
  ∑ i,(d i^p-(-d i)^p)*x i^q

variable {x d : Fin m → O} {W Q V : O[X]}

theorem poly_moment (P : O[X])
    (h : ∀ k≤P.natDegree, PowerSeries.X^f ∣ ∑ i,d i*x i^k) :
    PowerSeries.X^f ∣ ∑ i,d i*P.eval (x i) := by
  simp only [eval_eq_sum_range,mul_sum]
  rw [sum_comm]
  apply dvd_sum
  intro j hj
  have hv := dvd_mul_of_dvd_right (h j (Nat.le_of_lt_succ (mem_range.mp hj))) (P.coeff j)
  rw [mul_sum] at hv
  simp only [mul_left_comm (P.coeff j)] at hv
  exact hv

theorem weighted_low
    (hall : ∀ k,PowerSeries.X^Δ ∣ ∑ i,d i*x i^k)
    (hlow : ∀ k,k+1<m → PowerSeries.X^(Δ+n) ∣ ∑ i,d i*x i^k)
    (hQ : Q.natDegree≤2) (hV : W=Q+C (PowerSeries.X^n)*V) (hr : 2*r+q+1<m) :
    PowerSeries.X^(Δ+n) ∣ ∑ i,d i*(W^r*X^q).eval (x i) := by
  have he : C (PowerSeries.X^n) ∣ W-Q := ⟨_,by rw [hV,add_sub_cancel_left]⟩
  obtain ⟨H,hH⟩ := he.trans (sub_dvd_pow_sub_pow W Q r)
  have hd : (Q^r*X^q).natDegree≤2*r+q := by
    apply natDegree_mul_le.trans
    rw [natDegree_pow,natDegree_X_pow]
    rw [Nat.mul_comm 2];exact Nat.add_le_add_right (Nat.mul_le_mul_left r hQ) q
  have hh := poly_moment (Q^r*X^q) (fun j hj => hlow j (by omega))
  have hl := poly_moment (H*X^q) (fun j _ => hall j)
  have hu : PowerSeries.X^(Δ+n) ∣ PowerSeries.X^n*(∑ i,d i*(H*X^q).eval (x i)) := by
    rw [add_comm Δ,pow_add];exact mul_dvd_mul (dvd_refl _) hl
  rw [sub_eq_iff_eq_add] at hH
  convert dvd_add hu hh using 1
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [hH,add_mul,eval_add,mul_assoc,eval_mul,eval_C];ring

theorem mixed_moment
    (hall : ∀ k,PowerSeries.X^Δ ∣ ∑ i,d i*x i^k)
    (hlow : ∀ k,k+1<m → PowerSeries.X^(Δ+n) ∣ ∑ i,d i*x i^k)
    (hW : ∀ i,W.eval (x i)=d i^2)
    (hQ : Q.natDegree≤2) (hV : W=Q+C (PowerSeries.X^n)*V)
    (p q : ℕ) :
    PowerSeries.X^(if p+q<m then Δ+n else Δ) ∣ mixed x d p q := by
  rcases Nat.even_or_odd p with h|h
  · simp only [mixed,h.neg_pow,sub_self,zero_mul,sum_const_zero,dvd_zero]
  obtain ⟨r,hr⟩ := h
  have hh : mixed x d p q=2*∑ i,d i*(W^r*X^q).eval (x i) := by
    rw [mixed,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hr,show (-(d i))^(2*r+1) = -((d i)^(2*r+1)) from
      (show Odd (2*r+1) from ⟨r,rfl⟩).neg_pow _,eval_mul,eval_pow,hW,eval_pow,eval_X,
      pow_succ (d i) (2*r),pow_mul]
    ring
  rw [hh]
  apply dvd_mul_of_dvd_right
  split
  · exact weighted_low hall hlow hQ hV (by omega)
  exact poly_moment _ fun j _ => hall j

end StanleyM3.Conic
