module
public import StanleyM3.Cross.Reversal

/-! Through the critical order a quotient is linear in the varying parts of its factors. -/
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

theorem difference_product (F Y Z : TripleSeries) :
    dot3 F (Y*Z) = Y 0 * dot3 F Z + Z 0 * dot3 F Y -
      (Y 0 * Z 0 * ∑ i,F i) + dot3 F (center3 Y (Y 0)*center3 Z (Z 0)) := by
  simp only [dot3,Pi.mul_apply,center3,Fin.sum_univ_three]
  ring

theorem late_quotient (hy : Flat u Y) (hz : Flat u Z)
    (hp : (Y 0).coeff 0=1) (hn : n≤2*u)
    (hf : Low3 σ F) (ht : X^(σ+n) ∣ ∑ i,F i)
    (he : X^(σ+n) ∣ dot3 F Y) (hg : X^(σ+n) ∣ dot3 F (Y*Z)) :
    X^(σ+n) ∣ dot3 F Z := by
  have hv : Low3 n (center3 Y (Y 0)*center3 Z (Z 0)) := by
    intro i
    exact mono_dvd (times_low (hy i 0) (hz i 0)) (by omega)
  rw [difference_product] at hg
  apply unit_cancel hp
  exact (dvd_add_left (dvd_mul_of_dvd_right he _)).mp
    ((dvd_sub_left (dvd_mul_of_dvd_right ht _)).mp ((dvd_add_left (hf.dot hv)).mp hg))

theorem Kernel3.no_cell (h : Kernel3 k σ κ F) (hv : Flat u Y)
    (hs : n=u+κ) (hk : n<k) (hp : X^(σ+n+1) ∣ dot3 F Y)
    (hm : u<j) (hl : j<n) :
    X^(σ+n+1) ∣ dot3 F (cell Y j) := by
  have hd := h.null hv (by omega : n≤κ+u) (by omega) (mono_dvd hp (Nat.le_succ _))
  have he := X_pow_dvd_iff.mp hd j hl
  rw [sigma_coeff] at he
  have h₀ := h.reverse (u:=0) (Y:=iso (cells Y j)) (fun _ _ => by simp [Close])
    (le_refl κ) (by omega) (by rw [const_coeff,he,map_zero];exact dvd_zero _)
  rw [dot_cell,phi]
  exact mono_dvd (times_low h₀ (dvd_refl (X^j))) (by omega)

theorem high_cell (hf : Low3 σ F) (hi : n<j) : X^(σ+n+1) ∣ dot3 F (cell Y j) := by
  have hj : Low3 j (cell Y j) := fun _ => dvd_mul_left _ _
  exact mono_dvd (hf.dot hj) (by omega)

theorem flat_cell (ht : X^n ∣ ∑ i,F i) (hv : Flat u Y) (hj : j<u) :
    X^n ∣ dot3 F (cell Y j) := by
  rw [show cell Y j=copyS (cell Y j 0) by
    funext i
    rw [cell,hv.coeff hj i 0];rfl,dot_copy]
  exact dvd_mul_of_dvd_left ht _

theorem cell_sum (hf : Low3 σ F) (Y : TripleSeries) (n : ℕ) :
    Close (σ+n+1) (dot3 F Y) (∑ i ∈ range (n+1),dot3 F (cell Y i)) := by
  have he : (∑ i ∈ range (n+1),dot3 F (cell Y i)) =
      dot3 F (fun j => ∑ i ∈ range (n+1),cell Y i j) := by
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

theorem Kernel3.last_cell (h : Kernel3 k σ κ F) (hv : Flat u Y)
    (hs : n=u+κ) (hk : n<k) (hp : X^(σ+n+1) ∣ dot3 F Y) (hf : Low3 σ F) :
    Close (σ+n+1) (dot3 F (cell Y u)) (-dot3 F (cell Y n)) := by
  have ht := h.lower
  have he := (cell_sum hf Y n).symm.dvd hp
  rw [sum_range_succ,← add_sum_erase _ _ (mem_range.mpr (show u<n by omega)),
    add_right_comm (dot3 F _)] at he
  rw [Close,sub_neg_eq_add]
  apply (dvd_add_left _).mp he
  apply dvd_sum
  intro j hj
  rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with hl|hl
  · exact flat_cell (mono_dvd h.total (by omega)) hv hl
  exact h.no_cell hv hs hk hp hl (mem_range.mp (mem_erase.mp hj).2)

end StanleyM3.Cross
