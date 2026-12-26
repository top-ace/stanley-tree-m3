module
public import StanleyM3.Cross.Linear3

/-! The interval of paired columns immediately after the first varying upper tree. -/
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

structure RootRun (a s c k w H κ : ℕ) (l h u v : Multiset RTree)
    (x y : Fin 3 → RTree) : Prop extends Opening a 3 s c k w H l h u v x y where
  short : κ<H
  narrow_end : 2*(k+κ)<a
  before : Known l h k κ
  strict : ∀ i,k+κ<orders x y i

theorem equal_bar_Q (h : z.order=z'.order) : barR z.Q=barR z'.Q := by
  rw [Q_eq,Q_eq,map_add,map_add,Connected.bar_P,Connected.bar_P,h,HFT.High.same_bar_U h]

theorem cut_theta (p₀ : Opening a 3 s c k w H l h u v x y) (i t : Fin 3) :
    barR (top a k x i)-barR (top a k x t)=
      cells (cutP x) k i-cells (cutP x) k t := by
  rw [← map_sub,top,top,p₀.slope_sub (p₀.left_mem t) (p₀.left_mem i),map_add,map_sub,map_sub,
    equal_bar_Q ((p₀.kind_order (p₀.left_mem i)).trans
      (p₀.kind_order (p₀.left_mem t)).symm),sub_self,add_zero,cells,cells,cutP,cutP,
    geom_coeff,geom_coeff]
  rfl

variable (g₀ : RootRun a s c k w H κ l h u v x y)
include g₀

theorem RootRun.det (hj : k<j) (hj' : j≤k+κ) :
    PairedMark a k (a-j) x y := by
  obtain ⟨d,W,T,f⟩ := g₀.frames
  have hr : Reach a 3 s c k w H k d H (j-k) l h u v x y W (fun _ => T) := by
    refine ⟨f.record g₀.toOpening,by omega,by have := g₀.short;omega,?_⟩
    intro i;have := g₀.strict i;omega
  have hc : Known l h k (j-k) := fun z hz z' hz' =>
    (g₀.before _ hz _ hz').mono (by omega)
  have ht := hr.control hc
  rw [Nat.sub_self,show a-k-(j-k)=a-j by omega] at ht
  refine ⟨ht,?_⟩
  intro i
  rw [show a-j=a-k-(j-k) by omega]
  exact hr.matched_eq i (hc _ (g₀.left_mem i) _ (g₀.right_mem i))
    (by have := g₀.strict i;omega)

theorem RootRun.bar_line (hj : k<j) (hj' : j≤k+κ) :
    OnLine (cells (cutP x) k) (fun i => barR (slope (a-j) (x i))) := by
  intro i t b
  have hh := (g₀.det hj hj').exact_minor g₀.toOpening (by have := g₀.short;omega) b i t
  have he := congrArg barR hh
  rw [triangle,map_sub,map_mul,map_mul,map_sub,map_sub,map_sub,map_sub,map_zero,
    cut_theta g₀.toOpening,cut_theta g₀.toOpening] at he
  unfold col at he
  linear_combination he

theorem RootRun.present_same (hj : j≤k+κ) (i t : Fin 3) :
    Present (x i) j ↔ Present (x t) j := by
  have he := g₀.table.present g₀.maximal (show 2*j<a by have := g₀.narrow_end;omega)
  exact Iff.of_eq (he _ (g₀.left_mem i) _ (g₀.left_mem t))

theorem RootRun.mark_close (hj : j≤k+κ) (hp : Present (x i₀) j) (t : Fin 3) :
    Agree (k+κ-j+1) (product (x i₀) j) (product (x t) j) := by
  have hh := g₀.narrow_end
  by_cases he : j<k
  · have hs := g₀.failure.before.upper.same (g₀.left_mem i₀) (g₀.left_mem t)
      ((g₀.left_order i₀).trans (g₀.left_order t).symm)
    rw [hs.product_eq (by omega) (by rw [g₀.left_order];omega)]
    exact Agree.refl _ _
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
  have hk := g₀.present (g₀.left_mem i₀)
  have hk' := g₀.present (g₀.left_mem t)
  have hi := (present_shift hk (by rw [g₀.left_order];omega : k+(k+r)≤(x i₀).order)).mpr hp
  have hs := g₀.before _ (g₀.left_mem i₀) _ (g₀.left_mem t)
  have ht := (hs.present r (by omega)).mp hi
  rw [product,product,extend_route (by rw [g₀.left_order];omega) hk hi,
    extend_route (by rw [g₀.left_order];omega) hk' ht,hs.route_eq (by omega)
      (by rw [g₀.low_order (g₀.left_mem i₀)];omega),off_append,off_append]
  obtain ⟨_,_,_,f⟩ := g₀.frames
  exact (((f.record g₀.toOpening).trunks (g₀.left_mem i₀) (g₀.left_mem t)).mono
    (by have := g₀.short;omega)).mul (Agree.refl _ _)


theorem RootRun.same_K (hj : j≤k+κ) (i t : Fin 3) :
    barR (Path.K (x i) j)=barR (Path.K (x t) j) := by
  rw [Path.K,Path.K,map_add,map_add,map_sum,map_sum]
  congr 1
  apply sum_congr rfl
  intro b hb
  obtain ⟨hp,hb'⟩ := mem_Icc.mp hb
  have hv := g₀.present_same (hb'.trans hj) i t
  by_cases hx : Present (x i) b
  · have ht := hv.mp hx
    rw [summand,summand,ite_eq_left hx,ite_eq_left ht,map_mul,map_mul,
      equal_bar_Q ((hx.upper_order hp).trans (ht.upper_order hp).symm)]
    have hc := g₀.mark_close (hb'.trans hj) hx t
    rw [invLayer,invLayer,HFT.Profiles.inv_congr hc _ (by omega : j-b<k+κ-b+1)]
  rw [summand,summand,ite_eq_right hx,ite_eq_right (mt hv.mpr hx)]

theorem RootRun.coefficient (hj : j ≤ k+κ) :
    OnLine (cells (cutP x) k) (cells (cutP x) j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases lt_trichotomy j k with he|he|he
    · apply line_common
      intro i
      rw [cells,cells,cutP,cutP,geom_coeff,geom_coeff]
      exact congrArg barR (g₀.failure.prefix j he _ (g₀.left_mem i) _ (g₀.left_mem 0))
    · rw [he];exact line_self _
    have hf (i : Fin 3) : cells (cutP x) j i =
        barR (slope (a-j) (x i)) -
          ∑ n ∈ range j,barR (Path.K (x 0) (j-n))*cells (cutP x) n i := by
      rw [slope,← E_eq (g₀.left_order i),convolution _ (by rw [g₀.left_order];have := g₀.narrow_end;omega),
        sum_range_succ,Nat.sub_self,K_zero,one_mul,map_add,add_comm,add_sub_assoc,map_sum]
      have h₀ : (∑ n ∈ range j,barR (Path.K (x i) (j-n)*layer (x i).P n)) =
          ∑ n ∈ range j,barR (Path.K (x 0) (j-n))*cells (cutP x) n i := by
        apply sum_congr rfl
        intro n _
        rw [map_mul,g₀.same_K (by omega : j-n≤k+κ) i 0,cells,cutP,geom_coeff]
      rw [h₀,sub_self,add_zero,cells,cutP,geom_coeff]
    rw [funext hf]
    exact (g₀.bar_line he hj).sub (line_sum _ fun n hn =>
      (ih n (mem_range.mp hn) ((mem_range.mp hn).le.trans hj)).mul _)

end StanleyM3.Cross
