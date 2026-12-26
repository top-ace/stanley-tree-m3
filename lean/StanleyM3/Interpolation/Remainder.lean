module
public import StanleyM3.Interpolation.Variation

@[expose] public section
noncomputable section
namespace StanleyM3.Interpolation
open Finset Polynomial
open scoped Classical
variable {m n r l b : ℕ} {i j : Fin m}
variable {R S : Type*} [CommRing R] [CommRing S]
variable {x d b₀ : Fin m → R} {P Q H : R[X]}

def sec (z : R) (P : R[X]) := P /ₘ (X-C z)

def diff (x : Fin m → R) (P : R[X]) := (∑ j,sec (x j) P) - derivative P

def action (x : Fin m → R) (H P : R[X]) : R[X] :=
  (H*diff x P - P*derivative H) %ₘ nodes x

theorem sec_mul (z : R) (P : R[X]) :
    (X-C z)*sec z P = P-C (P.eval z) := by
  rw [sec,X_sub_C_mul_divByMonic_eq_sub_modByMonic,modByMonic_X_sub_C_eq_C_eval]

theorem one_term (x : Fin m → R) (i : Fin m) (P : R[X]) :
    ∑ j ∈ univ.erase i, C (P.eval (x j))*skipTwo x i j =
      P*derivative (except x i) - except x i * ∑ j ∈ univ.erase i,sec (x j) P := by
  rw [deriv_except,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [except_split x hj,mul_right_comm (X-C (x j)),sec_mul]
  ring

theorem one_diff (x : Fin m → R) (i : Fin m) (P : R[X]) :
    except x i * diff x P =
      except x i * (∑ j ∈ univ.erase i,sec (x j) P) -
        nodes x * derivative (sec (x i) P) := by
  rw [diff,← add_sum_erase _ _ (mem_univ i),nodes_split x i,
    ← divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative P (x i),sec]
  ring


theorem action_sub (x d : Fin m → R) (P : R[X]) :
    row x d * diff x P - P*derivative (row x d) -
        variation x d (fun i => P.eval (x i)) =
      nodes x * ∑ i, -C (d i)*derivative (sec (x i) P) := by
  rw [row,sum_mul,map_sum,mul_sum,← sum_sub_distrib,variation,sub_neg_eq_add,
    ← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc (C (d i)),one_diff,one_term,derivative_C_mul]
  ring

/-- Formula (K), with Y=-X. The sign from the m−1 factors is common
to both the weighted row and its variation. -/
theorem action_row [Nontrivial R] (x d b : Fin m → R) (P : R[X])
    (h : ∀ i,P.eval (x i) = b i) (hm : 0<m) :
    action x (row x d) P = variation x d b := by
  have he := action_sub x d P
  rw [show (fun i => P.eval (x i)) = b from funext h] at he
  rw [action,modByMonic_eq_of_dvd_sub (p₂:=variation x d b) (nodes_monic x) ⟨_,he⟩,
    (modByMonic_eq_self_iff (nodes_monic x)).mpr (degree_lt_degree
      ((variation_lt x d b hm).trans_eq (nodes_degree x).symm))]


theorem map_nodes (f : R →+* S) (x : Fin m → R) :
    (nodes x).map f = nodes (fun i => f (x i)) := by
  simp only [nodes,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C]

theorem map_action (f : R →+* S) (x : Fin m → R) (H P : R[X]) :
    (action x H P).map f = action (fun i => f (x i)) (H.map f) (P.map f) := by
  simp only [action,diff,sec,map_modByMonic f (nodes_monic x),map_nodes,Polynomial.map_sub,
    Polynomial.map_mul,Polynomial.map_sum,map_divByMonic f (monic_X_sub_C _),map_X,map_C,
    derivative_map]

def bilinear (x : Fin m → R) : R[X] →ₗ[R] R[X] →ₗ[R] R[X] :=
  LinearMap.mk₂ R (action x)
    (by intros; rw [action,action,action,← add_modByMonic,map_add]; congr 1;ring)
    (by intros; simp only [action,← modByMonicHom_apply,map_smul,smul_mul_assoc,mul_smul_comm,← smul_sub])
    (by intros; simp only [action,diff,sec,add_divByMonic,map_add,sum_add_distrib]
        rw [← add_modByMonic];congr 1;ring)
    (by intros; simp only [action,diff,sec,← divByMonicHom_apply,map_smul,← smul_sum,
          ← smul_sub,smul_mul_assoc,mul_smul_comm,← modByMonicHom_apply])


theorem action_add (x : Fin m → R) (H P Q : R[X]) :
    action x H (P+Q) = action x H P + action x H Q :=
  map_add (bilinear x H) P Q

theorem action_sub_right (x : Fin m → R) (H P Q : R[X]) :
    action x H (P-Q) = action x H P - action x H Q :=
  map_sub (bilinear x H) P Q

theorem action_C_mul (x : Fin m → R) (H P : R[X]) (a : R) :
    action x H (C a*P) = C a * action x H P := by
  simp only [← smul_eq_C_mul]
  exact map_smul (bilinear x H) a P

end StanleyM3.Interpolation
