module
public import StanleyM3.Many.Order

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {p q r' v w z : T} {s t : ℚ}

theorem Term.zero (p : T) : Term 0 p (p.coeff 0) := ⟨.bottom _,rfl⟩

theorem Van.term (h : Van n p) : Term n p (p.coeff n) := ⟨h,rfl⟩

theorem first_term (hp : p ≠ 0) : ∃ n t, Term n p t ∧ t ≠ 0 := by
  refine ⟨p.natTrailingDegree,_,⟨?_,rfl⟩,coeff_natTrailingDegree_ne_zero.mpr hp⟩
  exact X_pow_dvd_iff.mpr (fun k hk => coeff_eq_zero_of_lt_natTrailingDegree hk)

theorem Term.le (h : Term n p t) (ht : t ≠ 0) (h' : Van k p) : k ≤ n :=
  le_of_not_gt (fun he => ht (h.coeff.symm.trans (h'.at_zero he)))

theorem Term.mul (h : Term n p t) (h' : Term k q s) : Term (n+k) (p*q) (t*s) := by
  refine ⟨h.low.mul h'.low,?_⟩
  rw [← h.coeff,← h'.coeff]
  obtain ⟨P,hP⟩ := h.low.dvd
  obtain ⟨Q,hQ⟩ := h'.low.dvd
  rw [hP,hQ,mul_mul_mul_comm,← pow_add]
  simp only [coeff_X_pow_mul',le_refl,ite_true,Nat.sub_self,← constantCoeff_apply,map_mul]

theorem Term.scale (h : Term n p t) (k : ℕ) : Term (k+n) (X^k*p) t :=
  ⟨h.low.scale k,by rw [add_comm,coeff_X_pow_mul,h.coeff]⟩

theorem Term.unscale (h : Term (k+n) (X^k*p) t) : Term n p t :=
  ⟨h.low.unscale,by rw [← h.coeff,add_comm,coeff_X_pow_mul]⟩

theorem Term.add (h : Term n p s) (h' : Term n q t) : Term n (p+q) (s+t) :=
  ⟨h.low.add h'.low,by rw [coeff_add,h.coeff,h'.coeff]⟩

theorem Term.sub (h : Term n p s) (h' : Term n q t) : Term n (p-q) (s-t) :=
  ⟨h.low.sub h'.low,by rw [coeff_sub,h.coeff,h'.coeff]⟩

theorem Term.replace (h : Term n p t) (h' : Van (n+1) (q-p)) : Term n q t := by
  have hh := (h'.down (show n ≤ n+1 by omega)).add h.low
  rw [sub_add_cancel] at hh
  exact ⟨hh,(h'.same (Nat.lt_succ_self n)).trans h.coeff⟩

theorem Term.prod {ι : Type} {f : ι → T} {S : Finset ι} {k : ι → ℕ} {b : ι → ℚ}
    (h : ∀ i ∈ S,Term (k i) (f i) (b i)) :
    Term (∑ i ∈ S,k i) (∏ i ∈ S,f i) (∏ i ∈ S,b i) := by
  induction S using Finset.induction_on with
  | empty => simp; exact ⟨.bottom _,by simp⟩
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Term.cancel (h : Term n p t) (ht : t ≠ 0) (h' : Van (n+k) (p*q)) : Van k q := by
  by_cases hq : q=0
  · rw [hq]; exact .zero _
  obtain ⟨d,s,hd,hs⟩ := first_term hq
  exact hd.low.down (Nat.le_of_add_le_add_left ((h.mul hd).le (mul_ne_zero ht hs) h'))

end StanleyM3.Many
