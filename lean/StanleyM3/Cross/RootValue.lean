module
public import StanleyM3.Cross.Dot

/-! At the initial record the changing part of the slope consists of the path product and the kth omitted coefficient. -/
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
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable (p₀ : Probe a s c k w H J d e δ σ l h u v x y W P)
variable (g₀ : Stage a k k d₀ h₀ α β x)

theorem Opening.initial_marks (h : Opening a 3 s c k w H l h u v x y) (i t : Fin 3) :
    cutE a k x i-cutE a k x t=(cutC k x i+cell (cutP x) k i)-
      (cutC k x t+cell (cutP x) k t) := by
  obtain ⟨d,W,T,f⟩ := h.frames
  have he := congrArg geom (h.slope_sub (h.left_mem t) (h.left_mem i))
  rw [f.shape,f.shape,tag,tag,map_sub,map_add,map_sub,geom_layer,geom_layer,map_sub,
    geom_plug _ ((f.size i).trans (f.size t).symm)] at he
  rw [cutE,cutE,he,cutC,cutC,f.trunk h.half.le h.left_order f.left,
    f.trunk h.half.le h.left_order f.left,map_mul,map_mul,cell,cell,cutP,cutP]
  ring

include p₀

theorem Probe.profile_flat : Flat k (cutP x) := by
  intro i t
  exact geom_close (fun j hj => p₀.failure.prefix j hj _ (p₀.left_mem i) _ (p₀.left_mem t))

include g₀

theorem Probe.theta (hc : Hit (σ+(α+β)) (dot3 (gapE a (J+δ) x y) (cutC k x))) :
    k ≤ α+β ∧ Hit (σ+(α+β-k)) (phi (gapE a (J+δ) x y) (cells (cutP x) k)) := by
  let F := gapE a (J+δ) x y
  have ht := g₀.test p₀ p₀.endpoint
  have hv := g₀.beta_lt
  have hu := g₀.order
  have hd : X^(σ+(α+β)+1) ∣ dot3 F (cutC k x+cell (cutP x) k) := by
    apply (dot_translate (Y:=cutE a k x) (Z:=cutC k x+cell (cutP x) k)
      p₀.initial_marks (mono_dvd p₀.total (by omega : σ+(α+β)+1 ≤ σ+2*k))).symm.dvd
    exact mono_dvd ht (by omega)
  rw [dot_add,add_comm (dot3 F _)] at hd
  have hh : Hit (σ+(α+β)) (dot3 F (cell (cutP x) k)) := by
    apply hc.neg.congr
    apply Close.symm
    rw [Close,sub_neg_eq_add];exact hd
  have hl : k≤α+β := by
    have hm : Low3 k (cell (cutP x) k) := fun i => dvd_mul_left _ _
    have hi := hh.bounds (p₀.vector.low.dot hm)
    omega
  refine ⟨hl,?_⟩
  rw [show σ+(α+β-k)=σ+(α+β)-k by omega]
  exact (dot_cell_shift hh).2


omit g₀ in
theorem Probe.project (h : Stage a k J d e α β x) {γ : Const3} (hκ : κ<α)
    (hh : Hit (σ+κ) (phi (gapE a (J+δ) x y) γ)) :
    Hit (σ+κ) (phi (gapJ J δ x y) γ) := by
  have hσ := p₀.stop
  have hk := p₀.endpoint
  have ht := h.alpha_lt
  apply unit_hit (cutC_zero x J 0)
  apply hh.congr
  rw [phi,phi,dot3,dot3,mul_sum]
  apply Close.sum
  intro i _
  rw [← mul_assoc]
  exact (((p₀.jump i).mono (by omega)).trans
    (((h.trunks i 0).times (p₀.first.low i)).mono (by omega))).mul_right _

omit g₀ in
theorem Probe.index_bound (h : Stage a k J d e α β x) {γ : Const3} (hκ : κ<α)
    (hh : Hit (σ+κ) (phi (gapE a (J+δ) x y) γ)) : σ+κ<δ := by
  have hv := (p₀.project h hκ hh).degree
  have ht : ∀ i,(iso γ i).natDegree≤0 := fun i => by simp [iso]
  have he := degree_sum p₀.gap_degree ht
  have hp := p₀.distance
  exact lt_of_le_of_lt (hv.trans he) (by omega)

end StanleyM3.Cross
