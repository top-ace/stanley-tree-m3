module
public import StanleyM3.Interpolation.Remainder

@[expose] public section
noncomputable section
namespace StanleyM3.Interpolation
open Finset Polynomial
open scoped Classical
variable {m n r l b : ℕ} {i j : Fin m}
variable {R S : Type*} [CommRing R] [CommRing S]
variable {x d b₀ : Fin m → R} {P Q H : R[X]}

theorem sec_degree [Nontrivial R] (z : R) (P : R[X]) :
    (sec z P).natDegree = P.natDegree-1 := by
  rw [sec,natDegree_divByMonic _ (monic_X_sub_C _),natDegree_X_sub_C]

theorem diff_degree [Nontrivial R] (x : Fin m → R) (P : R[X]) :
    (diff x P).natDegree ≤ P.natDegree-1 := by
  unfold diff
  exact (natDegree_sub_le ..).trans (max_le (natDegree_sum_le_of_forall_le _ _
    fun _ _ => (sec_degree ..).le) (natDegree_derivative_le P))

theorem sec_top [Nontrivial R] (z : R) (hp : P.natDegree ≤ n+1) :
    (sec z P).coeff n = P.coeff (n+1) := by
  have h : (sec z P).natDegree < n+1 := by rw [sec_degree];omega
  unfold sec at h
  rw [sec,coeff_divByMonic_X_sub_C_rec,coeff_eq_zero_of_natDegree_lt h,mul_zero,add_zero]

theorem diff_top [Nontrivial R] (x : Fin m → R) (hp : P.natDegree ≤ n+1) :
    (diff x P).coeff n = (m-(n+1:R))*P.coeff (n+1) := by
  simp only [diff,coeff_sub,finsetSum_coeff,sec_top _ hp,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,coeff_derivative]
  ring

theorem action_const [Nontrivial R] (x : Fin m → R) (a : R) (hp : P.natDegree < m) :
    action x (C a) P = C a*diff x P := by
  rw [action,derivative_C,mul_zero,sub_zero,(modByMonic_eq_self_iff (nodes_monic x)).mpr]
  exact degree_lt_degree (lt_of_le_of_lt ((natDegree_C_mul_le ..).trans (diff_degree ..))
    (by rw [nodes_degree];omega))

theorem degree_from_action [IsDomain R] [CharZero R] (x : Fin m → R)
    {a : R} (ha : a ≠ 0) (hp : P.natDegree < m)
    (h : ∀ l, b ≤ l → (action x (C a) P).coeff l = 0) : P.natDegree ≤ b := by
  by_contra! hb
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show P.natDegree ≠ 0 by omega)
  have hz := h n (by omega)
  rw [action_const x _ hp,coeff_C_mul,diff_top x (n:=n) hn.le] at hz
  have hf : (m:R) - (n+1:R) ≠ 0 := sub_ne_zero.mpr (by
    rw [← Nat.cast_succ]
    exact fun he => (show m ≠ n.succ by omega) (Nat.cast_injective he))
  have he := (mul_eq_zero.mp (mul_eq_zero.mp hz |>.resolve_left ha)).resolve_left hf
  rw [Nat.succ_eq_add_one] at hn
  rw [← hn] at he
  have hP : P ≠ 0 := by intro he;rw [he,natDegree_zero] at hb;omega
  exact leadingCoeff_ne_zero.mpr hP he

theorem constant_from_action [IsDomain R] [CharZero R] (x : Fin m → R)
    {a : R} (ha : a ≠ 0) (hp : P.natDegree < m)
    (h : action x (C a) P = 0) : P = C (P.coeff 0) := by
  exact eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero
    (degree_from_action x ha hp (fun l _ => by rw [h,coeff_zero])))

theorem action_at_zero [Nontrivial R] (x : Fin m → R) (hx : ∀ i,x i=0)
    (a : R) (hp : P.natDegree < m) (n : ℕ) :
    (action x (C a) P).coeff n = a * ((m-(n+1:R))*P.coeff (n+1)) := by
  rw [action_const x _ hp,coeff_C_mul,diff,coeff_sub,finsetSum_coeff]
  simp only [hx,sec,coeff_divByMonic_X_sub_C_rec P (0:R) n,zero_mul,add_zero,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,coeff_derivative]
  ring

end StanleyM3.Interpolation
