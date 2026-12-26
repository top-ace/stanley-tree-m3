module
public import StanleyM3.Many.Tests

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x D y z : Fin m → T} {S : Finset (Fin m)}

def eraseSum (x D : Fin m → T) (S : Finset (Fin m)) (k : ℕ) :=
  ∑ i, D i*x i^k*∏ j ∈ S,(x i-x j)

def value (x : Fin m → T) (i : Fin m) := (x i).coeff 0

def edge (x D : Fin m → T) (f r : ℕ) := (moments x D (m-r)).coeff f

theorem erase_empty (x D : Fin m → T) (k : ℕ) : eraseSum x D ∅ k=moments x D k := by
  simp [eraseSum,moments]

theorem erase_step (x D : Fin m → T) (k : ℕ) (hi : i ∉ S) :
    eraseSum x D (insert i S) k=eraseSum x D S (k+1)-x i*eraseSum x D S k := by
  rw [eraseSum,eraseSum,eraseSum,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [prod_insert hi,pow_succ];ring

theorem coeff_low_mul {p q : T} (h : Van f p) :
    (q*p).coeff f=q.coeff 0*p.coeff f := by
  simpa only [zero_add] using ((Term.zero q).mul h.term).coeff

variable (p : Tests x D f n r)
include p

theorem Tests.erase_all (S : Finset (Fin m)) (k : ℕ) : Van f (eraseSum x D S k) := by
  induction S using Finset.induction_on generalizing k with
  | empty => rw [erase_empty];exact p.all _
  | @insert i S hi ih => rw [erase_step _ _ _ hi];exact (ih _).sub ((ih _).left _)

theorem Tests.erase_low (h : k+S.card+r<m) : Van (f+n) (eraseSum x D S k) := by
  induction S using Finset.induction_on generalizing k with
  | empty => rw [erase_empty];exact p.low _ (by simp at h; exact h)
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at h
    rw [erase_step _ _ _ hi]
    exact (ih (by omega)).sub ((ih (by omega)).left _)

theorem Tests.erase_front (hn : 0<n) (h : k+S.card+r=m) :
    (eraseSum x D S k).coeff f = edge x D f r := by
  induction S using Finset.induction_on generalizing k with
  | empty => rw [erase_empty,edge,show m-r=k by simp at h;omega]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at h
    rw [erase_step _ _ _ hi,coeff_sub,ih (by omega),
      coeff_low_mul (p.erase_all ..),(p.erase_low (by omega : k+S.card+r<m)).at_zero
        (show f<f+n by omega),mul_zero,sub_zero]

theorem Tests.erase_second (hn : 0<n) (h : k+S.card+r=m+1) (hr : 0<r) :
    (eraseSum x D S k).coeff f = edge x D f (r-1) -
      (∑ i ∈ S,value x i)*edge x D f r := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    rw [erase_empty,edge,show m-(r-1)=k by simp at h;omega,sum_empty,zero_mul,sub_zero]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at h
    rw [erase_step _ _ _ hi,coeff_sub,ih (by omega),
      coeff_low_mul (p.erase_all ..),p.erase_front hn (by omega),sum_insert hi,value]
    ring

end StanleyM3.Many
