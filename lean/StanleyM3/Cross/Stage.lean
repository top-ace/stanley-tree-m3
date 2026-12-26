module
public import StanleyM3.Cross.LastReverse

/-! The three geometric contact orders at a paired record. -/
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

structure Stage (a k K d e α β : ℕ) (x : Fin 3 → RTree) : Prop where
  width : d ≤ k
  endpoint : k ≤ K
  bound : e ≤ α
  low : 0 < α
  order : α ≤ β
  high : β < d
  leading : ∀ i,Close d (cutE a K x i) (cutC K x i)
  spacing : ∃ i t b,Spacing (cutE a K x) α β i t b

variable (f : Record a 3 s c k w H K d e l h u v x y W P)
include f

theorem Record.profile_contact (hi : i₀ ≠ t₀) :
    ∃ j,e ≤ j ∧ j < d ∧ Hit j (cutC K x i₀-cutC K x t₀) := by
  obtain ⟨j,hp,hb,hj⟩ := cutP_hit ((f.size i₀).trans (f.size t₀).symm) (f.inj.ne hi)
  have h₀ := (Hit.unit (geom_zero (off_zero (P i₀)))).mul hj
  rw [zero_add] at h₀
  rw [f.size] at hb
  have hv : Hit j (cutC K x i₀-cutC K x t₀) := by
    apply h₀.congr
    rw [cutC,cutC,f.left_trunk,f.left_trunk,map_mul,map_mul,mul_sub]
    exact (Close.refl ..).sub (((geom_close (f.earlier i₀ t₀)).mono (by omega)).mul_right _)
  exact ⟨j,hv.bounds (geom_close (f.trunks (f.left_mem i₀) (f.left_mem t₀))),by omega,hv⟩

theorem Record.stage : ∃ α β,Stage a k K d e α β x := by
  obtain ⟨α,β,i,t,b,hh⟩ := spacing_exists (Y:=cutC K x) fun i t hi => by
    obtain ⟨_,_,_,he⟩ := f.profile_contact hi
    exact sub_ne_zero.mp he.ne
  obtain ⟨_,h₀,_,hp⟩ := f.profile_contact hh.ac.symm
  obtain ⟨_,_,h₁,hq⟩ := f.profile_contact hh.ab.symm
  have hα := h₀.trans_eq (hp.unique hh.far)
  have hβ := (hh.branch.unique hq).trans_lt h₁
  have hc : ∀ i,Close d (cutE a K x i) (cutC K x i) :=
    fun i => geom_close (f.first (f.left_mem i))
  exact ⟨α,β,f.width,f.endpoint,hα,f.positive_e.trans_le hα,hh.sorted,hβ,hc,
    i,t,b,hh.transfer (fun i => (hc i).symm) hβ⟩

omit f
variable (g₀ : Stage a k K d₀ h₀ α β x)
include g₀

theorem Stage.beta_lt : β<k := g₀.high.trans_le g₀.width

theorem Stage.alpha_lt : α<k := g₀.order.trans_lt g₀.beta_lt

theorem Stage.contact (i t : Fin 3) : Close α (cutE a K x i) (cutE a K x t) := by
  obtain ⟨_,_,_,hh⟩ := g₀.spacing
  exact hh.common i t

theorem Stage.trunks (i t : Fin 3) : Close α (cutC K x i) (cutC K x t) := by
  obtain ⟨_,_,_,hh⟩ := g₀.spacing
  exact (hh.transfer g₀.leading g₀.high).common i t

theorem Stage.varies :
    ∃ i t,(cutC K x i).coeff α ≠ (cutC K x t).coeff α := by
  obtain ⟨a,b,c,hh⟩ := g₀.spacing
  exact ⟨c,a,by
    rw [← sub_ne_zero,← coeff_sub]
    exact (hh.transfer g₀.leading g₀.high).far.2⟩


variable (p₀ : Probe a s c k w H J d e δ σ l h u v x y W P)
include p₀

theorem Stage.test (hb : K ≤ J) :
    X^(σ+k+α) ∣ dot3 (gapE a (J+δ) x y) (cutE a K x) :=
  p₀.test (by have := p₀.distance;omega) (.inl hb) g₀.alpha_lt.le
    (g₀.alpha_lt.le.trans g₀.endpoint) (fun i => g₀.contact i 0)

theorem Stage.test3 (hb : K ≤ J) :
    ∃ i t b,Test3 k σ α β (gapE a (J+δ) x y) (cutE a K x) i t b := by
  obtain ⟨i,t,b,hh⟩ := g₀.spacing
  exact ⟨i,t,b,hh,g₀.beta_lt,p₀.vector,p₀.total,g₀.test p₀ hb⟩

theorem Stage.reverse (hb : K ≤ J)
    (hv : X^(σ+(α+β)+1) ∣ singleRow (gapE a (J+δ) x y) (cutC K x)) :
    Hit (σ+(α+β)) (dot3 (gapE a (J+δ) x y) (cutC K x)) := by
  obtain ⟨_,_,_,hh⟩ := g₀.test3 p₀ hb
  exact hh.reverse g₀.leading g₀.high (cutC_zero x K) hv

omit g₀ in
theorem Probe.last (h : Stage a k J d e α β x) :
    Hit (σ+(α+β)) (dot3 (gapE a (J+δ) x y) (cutC J x)) :=
  h.reverse p₀ le_rfl (p₀.last_reciprocal h.beta_lt h.order (fun i => h.trunks i 0))

end StanleyM3.Cross
