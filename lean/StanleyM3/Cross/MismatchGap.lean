module
public import StanleyM3.Cross.Geometric

/-! The first nonzero term of the new mark difference is carried by the new upper trees. -/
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
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable (p₀ : Mismatch a 3 s c k w H J d e δ l h u v x y W P)

structure First3 (n : ℕ) (F : TripleSeries) : Prop where
  low : Low3 n F
  sharp : ∃ i,Hit n (F i)

theorem first3_of_ne (hn : ∃ i,F i ≠ 0) : ∃ n,First3 n F := by
  let S := univ.filter fun i => F i ≠ 0
  obtain ⟨i,hi⟩ := hn
  obtain ⟨t,ht,hh⟩ := exists_min_image S (fun i => (F i).natTrailingDegree) ⟨i,by simp [S,hi]⟩
  refine ⟨_,?_,t,hit_exists (mem_filter.mp ht).2⟩
  intro j
  by_cases he : F j=0
  · rw [he];exact dvd_zero _
  exact mono_dvd (hit_exists he).1 (hh j (by simp [S,he]))

include p₀

theorem Mismatch.arrival (hz : z ∈ l+h) : (underneath J δ z).order=δ :=
  (p₀.arrives z hz).upper_order p₀.distance

theorem Mismatch.gap_degree (i : Fin 3) :
    (gapJ J δ x y i).natDegree≤δ-1 :=
  (natDegree_sub_le ..).trans (max_le (cutP_bound (p₀.arrival (p₀.left_mem i)))
    (cutP_bound (p₀.arrival (p₀.right_mem i))))

theorem Mismatch.first_gap : ∃ σ,0<σ ∧ σ<δ ∧ First3 σ (gapJ J δ x y) := by
  obtain ⟨i,hi⟩ := p₀.wrong
  obtain ⟨_,_,_,hh⟩ := cutP_hit ((p₀.arrival (p₀.left_mem i)).trans
    (p₀.arrival (p₀.right_mem i)).symm) hi
  obtain ⟨σ,hσ⟩ := first3_of_ne (F:=gapJ J δ x y) ⟨i,hh.ne⟩
  obtain ⟨j,hj⟩ := hσ.sharp
  have hv := hj.degree.trans (p₀.gap_degree j)
  have hp := p₀.distance
  refine ⟨σ,Nat.pos_of_ne_zero ?_,by omega,hσ⟩
  rintro rfl
  apply hj.2
  rw [gapJ,coeff_sub,geom_zero (P_zero _),geom_zero (P_zero _),sub_self]

theorem Mismatch.unpaired (i : Fin 3) :
    gapE a (J+δ) x y i = cutC J x i * gapJ J δ x y i +
      C ((cutP x i-cutP y i).coeff (J+δ))*X^(J+δ) := by
  have he := congrArg geom (p₀.reaches.unpaired i p₀.prior p₀.arrives)
  rw [map_sub,map_add,geom_layer,map_sub,map_sub,geom_plug _ ((p₀.arrival (p₀.left_mem i)).trans
    (p₀.arrival (p₀.right_mem i)).symm),add_comm] at he
  rw [gapE,Pi.sub_apply,cutE,cutE,← Nat.sub_sub]
  exact he

theorem Mismatch.jump (i : Fin 3) :
    Close (J+δ) (gapE a (J+δ) x y i) (cutC J x i * gapJ J δ x y i) := by
  rw [p₀.unpaired,Close,add_sub_cancel_left]
  exact dvd_mul_left _ _

theorem Mismatch.first_jump (hs : σ<δ) (hf : First3 σ (gapJ J δ x y)) :
    First3 σ (gapE a (J+δ) x y) := by
  have hv (i : Fin 3) := (p₀.jump i).mono (show σ+1 ≤ J+δ by omega)
  refine ⟨fun i => ((hv i).mono (Nat.le_succ _)).dvd (dvd_mul_of_dvd_right (hf.low i) _),?_⟩
  obtain ⟨i,hi⟩ := hf.sharp
  have hh := (Hit.unit (cutC_zero x J i)).mul hi
  rw [zero_add] at hh
  exact ⟨i,hh.congr (hv i).symm⟩

end StanleyM3.Cross
