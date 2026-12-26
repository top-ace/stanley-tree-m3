module
public import StanleyM3.Cross.RootRoom

/-! Columns collinear with a fixed nonconstant vector. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {k n d j σ r t u s κ Δ i q : ℕ} {a b c : Fin 3}
variable {A B C' : Series} {F G Y Z L M : TripleSeries} {R' S' : Fin 3 → ℚ[X]}

def OnLine (R S : Const3) :=
  ∀ i j b,(R i-R b)*(S j-S b)=(R j-R b)*(S i-S b)

theorem line_common (R S : Const3) (hc : ∀ i,S i=S 0) : OnLine R S := by
  intro i j b
  rw [hc i,hc j,hc b,sub_self,mul_zero,mul_zero]

theorem line_other (R S : Const3) (hc : ∀ i,R i=R 0) : OnLine R S := by
  intro i j b
  rw [hc i,hc j,hc b,sub_self,zero_mul,zero_mul]

theorem line_self (R : Const3) : OnLine R R := fun _ _ _ => mul_comm ..

theorem OnLine.sub {T : Const3} (h : OnLine R' S') (g : OnLine R' T) :
    OnLine R' (fun i => S' i-T i) := by
  intro i j b
  linear_combination h i j b-g i j b

theorem OnLine.mul (h : OnLine R' S') (A : ℚ[X]) :
    OnLine R' (fun i => A*S' i) := by
  intro i j b
  linear_combination A*h i j b

theorem line_sum {ι : Type} (S : Finset ι) {f : Fin 3 → ι → ℚ[X]}
    (h : ∀ t ∈ S,OnLine R' (fun i => f i t)) :
    OnLine R' (fun i => ∑ t ∈ S,f i t) := by
  intro i j b
  rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum,mul_sum]
  exact sum_congr rfl (fun t ht => h t ht i j b)

theorem on_dot (h : OnLine R' S') (a b : Fin 3) :
    C (R' a-R' b)*phi F S'=C (S' a-S' b)*phi F R'+
      (C (R' a-R' b)*C (S' b)-C (S' a-S' b)*C (R' b))*∑ i,F i := by
  rw [phi,phi,dot3,dot3,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hv := congrArg (C : ℚ[X] →+* Series) (h a i b)
  simp only [map_mul,map_sub] at hv
  simp only [map_sub,iso]
  linear_combination F i*hv

theorem OnLine.charge (h : OnLine R' S') (hh : Hit (σ+κ) (phi F R'))
    (ht : X^(σ+κ+1) ∣ ∑ i,F i) : X^(σ+κ) ∣ phi F S' := by
  have he : ∃ i,R' i≠R' 0 := by
    by_contra! he
    apply hh.2
    have hv : iso R'=copyS (C (R' 0)) := funext fun i => congrArg C (he i)
    rw [phi,hv,dot_copy]
    exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_left ht _) _ (Nat.lt_succ_self _)
  obtain ⟨i,hi⟩ := he
  apply cancel_low (const_hit (sub_ne_zero.mpr hi))
  rw [zero_add,on_dot h]
  exact dvd_add (dvd_mul_of_dvd_right hh.1 _)
    (dvd_mul_of_dvd_right (mono_dvd ht (Nat.le_succ _)) _)

theorem charge_contra (hh : Hit (σ+κ) (phi F (cells Y k)))
    (hf : Low3 σ F) (ht : X^(σ+2*k) ∣ ∑ i,F i) (hk : κ<k) (hy : Flat k Y)
    (hl : ∀ j,k < j → j ≤ k+κ → OnLine (cells Y k) (cells Y j))
    (hv : X^(σ+(k+κ)+1) ∣ dot3 F Y) : False := by
  have h₀ : Hit (σ+(k+κ)) (dot3 F (cell Y k)) := by
    rw [dot_cell,show σ+(k+κ)=σ+κ+k by omega]
    exact hh.mul ⟨dvd_refl _,by rw [coeff_X_pow,ite_eq_left rfl];exact one_ne_zero⟩
  let S := range (k+κ+1)
  have h₁ : Close (σ+(k+κ)+1) (dot3 F Y) (∑ j ∈ S,dot3 F (cell Y j)) := by
    have he : (∑ j ∈ S,dot3 F (cell Y j)) = dot3 F (fun i => ∑ j ∈ S,cell Y j i) := by
      simp only [dot3,mul_sum]
      rw [sum_comm]
    rw [he,add_assoc]
    apply dot_close hf
    intro i
    apply Close.of_coeff
    intro j hj
    rw [finsetSum_coeff,sum_eq_single_of_mem j (mem_range.mpr hj)]
    · rw [cell,coeff_C_mul_X_pow,ite_eq_left rfl]
    intro t _ hn
    rw [cell,coeff_C_mul_X_pow]
    simp [hn.symm]
  have he := h₁.symm.dvd hv
  rw [← add_sum_erase _ _ (show k ∈ S from mem_range.mpr (by omega))] at he
  apply h₀.2
  apply X_pow_dvd_iff.mp ((dvd_add_left _).mp he) _ (Nat.lt_succ_self _)
  apply dvd_sum
  intro j hj
  have hn := (mem_erase.mp hj).1
  have hj' := mem_range.mp (mem_erase.mp hj).2
  rcases lt_or_gt_of_ne hn with h|h
  · rw [show cell Y j=copyS (C ((Y 0).coeff j)*X^j) from funext fun i => by
      rw [cell,hy.coeff h i 0];rfl,dot_copy]
    exact dvd_mul_of_dvd_left (mono_dvd ht (by omega)) _
  rw [dot_cell]
  exact mono_dvd (times_low ((hl j h (by omega)).charge hh
    (mono_dvd ht (by omega))) (dvd_refl (X^j))) (by omega)

end StanleyM3.Cross
