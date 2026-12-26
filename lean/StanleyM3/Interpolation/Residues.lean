module
public import StanleyM3.Interpolation.Nodes

@[expose] public section
noncomputable section
namespace StanleyM3.Interpolation
open Finset Polynomial
open scoped Classical
variable {m n r l b : ℕ} {i j : Fin m}
variable {F : Type*} [Field F]
variable {x d : Fin m → PowerSeries F} {H P Q : (PowerSeries F)[X]} {a : F}
variable {Δ f : ℕ} {z : PowerSeries F}

/-- Equation (resweights). The precision is n=u+1. The maximum
derivative order need not be stipulated separately. -/
structure Residues (x d : Fin m → PowerSeries F) (H : (PowerSeries F)[X])
    (z : PowerSeries F) (Δ n : ℕ) : Prop where
  distinct : Function.Injective x
  size : 4 ≤ m
  positive : 0 < n
  row_eq : row x d=C (t F^Δ)*H
  flat : H.map (jet F n)=C (jet F n z)
  unit : red F z ≠ 0

variable (h : Residues x d H z Δ n)
include h

theorem Residues.moment (P : (PowerSeries F)[X]) :
    ∑ i,d i * P.eval (x i) = t F^Δ * ((H*P)%ₘ nodes x).coeff (m-1) := by
  rw [← row_top x (fun i => d i*P.eval (x i)),← row_mul_mod h.distinct d
    (by have := h.size;omega) P,h.row_eq,mul_assoc,C_mul_mod,coeff_C_mul]

theorem Residues.moment_power (l : ℕ) :
    ∑ i,d i*x i^l = t F^Δ * ((H*X^l)%ₘ nodes x).coeff (m-1) := by
  simpa only [eval_pow,eval_X] using h.moment (X^l)

theorem Residues.all (l : ℕ) : t F^Δ ∣ ∑ i,d i*x i^l := by
  rw [h.moment_power]
  exact dvd_mul_right _ _

theorem Residues.flat_test (hp : (P.map (jet F n)).natDegree < m) :
    jet F n (((H*P)%ₘ nodes x).coeff (m-1)) =
      jet F n z * (P.map (jet F n)).coeff (m-1) := by
  let _ := jet_ne F h.positive
  rw [← coeff_map,map_modByMonic _ (nodes_monic x),Polynomial.map_mul,h.flat,map_nodes,
    C_mul_mod,(modByMonic_eq_self_iff (nodes_monic _)).mpr,coeff_C_mul]
  exact degree_lt_degree (by rw [nodes_degree];exact hp)

theorem Residues.low (l : ℕ) (hl : l+1 < m) : t F^(Δ+n) ∣ ∑ i,d i*x i^l := by
  let _ := jet_ne F h.positive
  rw [h.moment_power,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ t_nonzero),
    ← jet_zero,h.flat_test,Polynomial.map_pow,map_X,coeff_X_pow,ite_eq_right (by omega),mul_zero]
  rw [Polynomial.map_pow,map_X,natDegree_X_pow];omega


theorem Residues.reduce_constant {y v : PowerSeries F} (he : jet F n y = jet F n v) :
    red F y=red F v := by
  have hd := (jet_zero (y-v) n).mp (by rw [map_sub,he,sub_self])
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact PowerSeries.X_dvd_iff.mp (dvd_trans (dvd_pow_self _ h.positive.ne') hd)

theorem Residues.reduced : H.map (red F) = C (red F z) := by
  ext j
  rw [← map_C,coeff_map,coeff_map]
  apply h.reduce_constant
  rw [← coeff_map,← coeff_map,h.flat,map_C]

theorem Residues.front :
    PowerSeries.coeff Δ (∑ i,d i*x i^(m-1)) ≠ 0 := by
  let _ := jet_ne F h.positive
  have hm := h.size
  rw [h.moment_power,PowerSeries.coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  refine (h.reduce_constant (v:=z) ?_).trans_ne h.unit
  rw [h.flat_test,Polynomial.map_pow,map_X,coeff_X_pow,ite_eq_left rfl,mul_one]
  rw [Polynomial.map_pow,map_X,natDegree_X_pow];omega

theorem Residues.eliminate (hp : (P.map (jet F n)).natDegree < m)
    (hv : t F^(Δ+n) ∣ ∑ i,d i * P.eval (x i)) :
    (P.map (jet F n)).coeff (m-1) = 0 := by
  rw [h.moment,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ t_nonzero),← jet_zero,
    h.flat_test hp,(unit_jet h.unit).mul_right_eq_zero] at hv
  exact hv

theorem Residues.triangular (hp : P.natDegree < m)
    (hv : ∀ l, l+b+1 < m → t F^(Δ+n) ∣ ∑ i,d i * (P*X^l).eval (x i)) :
    (P.map (jet F n)).natDegree ≤ b := by
  let _ := jet_ne F h.positive
  by_contra! hb
  let A := P.map (jet F n)
  have hl : A.natDegree < m := natDegree_map_le.trans_lt hp
  let s := m-1-A.natDegree
  have hs : s+b+1<m := by unfold s;change b < A.natDegree at hb;omega
  have he : m-1=A.natDegree+s := by unfold s;omega
  have hd : ((P*X^s).map (jet F n)).natDegree < m := by
    rw [Polynomial.map_mul,Polynomial.map_pow,map_X]
    apply natDegree_mul_le.trans_lt
    rw [natDegree_X_pow]
    change A.natDegree+s < m
    omega
  have hz := h.eliminate hd (hv s hs)
  rw [Polynomial.map_mul,Polynomial.map_pow,map_X,he,coeff_mul_X_pow] at hz
  have hn : A ≠ 0 := by
    intro h₀
    change b < A.natDegree at hb
    rw [h₀,natDegree_zero] at hb;omega
  exact leadingCoeff_ne_zero.mpr hn hz

end StanleyM3.Interpolation
