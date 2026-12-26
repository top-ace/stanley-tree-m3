module
public import StanleyM3.Interpolation.Jet

@[expose] public section
noncomputable section
namespace StanleyM3.Interpolation
open Finset Polynomial
open scoped Classical
variable {m n r l b : ℕ} {i j : Fin m}
variable {R S : Type*} [CommRing R] [CommRing S]
variable {x d b₀ : Fin m → R} {P Q H : R[X]}

theorem eval_nodes (x : Fin m → R) (i : Fin m) :
    (nodes x).eval (x i) = 0 := by
  rw [nodes_split x i,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul]

theorem eval_deriv_nodes (x : Fin m → R) (i : Fin m) :
    (derivative (nodes x)).eval (x i) = (except x i).eval (x i) := by
  rw [nodes_split x i,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,
    one_mul,eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]

theorem eval_deriv_ne [IsDomain R] (hx : Function.Injective x) (i : Fin m) :
    (derivative (nodes x)).eval (x i) ≠ 0 := by
  rw [eval_deriv_nodes,except,eval_prod]
  exact prod_ne_zero_iff.mpr fun j hj => by
    rw [eval_sub,eval_X,eval_C]
    exact sub_ne_zero.mpr (hx.ne (mem_erase.mp hj).1.symm)

theorem eval_row (x d : Fin m → R) (i : Fin m) :
    (row x d).eval (x i) = d i*(derivative (nodes x)).eval (x i) := by
  rw [row,eval_finsetSum,sum_eq_single_of_mem i (mem_univ _),eval_mul,eval_C,eval_deriv_nodes]
  intro j _ h
  rw [except_split x (mem_erase.mpr ⟨h.symm,mem_univ _⟩ : i ∈ univ.erase j),
    eval_mul,eval_mul,eval_sub,eval_X,eval_C,eval_C,sub_self,zero_mul,mul_zero]

theorem nodes_dvd [IsDomain R] (hx : Function.Injective x)
    (h : ∀ i, P.eval (x i) = 0) : nodes x ∣ P := by
  rw [← modByMonic_eq_zero_iff_dvd (nodes_monic x)]
  apply eq_of_degrees_lt_of_eval_index_eq univ hx.injOn
  · simpa only [card_univ,Fintype.card_fin,degree_eq_natDegree (nodes_monic x).ne_zero,
      nodes_degree] using degree_modByMonic_lt P (nodes_monic x)
  · simp
  intro i _
  rw [modByMonic_eq_sub_mul_div,eval_sub,eval_mul,eval_nodes,h,zero_mul,sub_zero,eval_zero]

theorem except_degree [Nontrivial R] (x : Fin m → R) (i : Fin m) :
    (except x i).natDegree=m-1 := by
  rw [except,natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
  simp

theorem row_degree [Nontrivial R] (x d : Fin m → R) :
    (row x d).natDegree ≤ m-1 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le ..).trans_eq (except_degree x i)

theorem row_top [Nontrivial R] (x d : Fin m → R) :
    (row x d).coeff (m-1) = ∑ i,d i := by
  rw [row,finsetSum_coeff]
  refine sum_congr rfl fun i _ => ?_
  have hm : (except x i).Monic := monic_prod_X_sub_C .. 
  rw [coeff_C_mul,← except_degree x i,hm.coeff_natDegree,mul_one]


theorem row_mul_mod [IsDomain R] (hx : Function.Injective x) (d : Fin m → R) (hm : 0<m)
    (P : R[X]) : (row x d * P) %ₘ nodes x = row x (fun i => d i * P.eval (x i)) := by
  let V := row x (fun i => d i * P.eval (x i))
  have hh : nodes x ∣ row x d * P - V := by
    apply nodes_dvd hx
    intro i
    unfold V
    rw [eval_sub,eval_mul,eval_row,eval_row]
    ring
  rw [modByMonic_eq_of_dvd_sub (nodes_monic x) hh,(modByMonic_eq_self_iff (nodes_monic x)).mpr]
  apply degree_lt_degree
  rw [nodes_degree]
  exact (row_degree ..).trans_lt (by omega)

theorem C_mul_mod (a : R) (P Q : R[X]) :
    (C a*P) %ₘ Q=C a*(P %ₘ Q) := by
  rw [← smul_eq_C_mul,← smul_eq_C_mul,← modByMonicHom_apply,map_smul];rfl

end StanleyM3.Interpolation
