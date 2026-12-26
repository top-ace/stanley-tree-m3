module
public import StanleyM3.Cross.RootValue

/-! A two-by-two minor bounds the degree of the first nonzero root test. -/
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

variable {F' : Const3}

theorem project_minor {a b c : Fin 3} (ho : Order3 a b c)
    (ht : (∑ i,F i)=0) (hy : dot3 F Y=0) (Z : TripleSeries) :
    dot3 F Z*(Y c-Y a) = F b*((Z b-Z a)*(Y c-Y a)-(Z c-Z a)*(Y b-Y a)) := by
  rw [ho.center,ht,zero_mul,zero_add]
  rw [ho.center,ht,zero_mul,zero_add] at hy
  linear_combination (Z c-Z a)*hy

theorem mark_degree (i : Fin 3) (h : Present (x i) k) (hk : 0<k) :
    (cutC k x i).natDegree ≤ k-1 := by
  have h₀ : route (x i) k ≠ [] := by
    intro he
    have hv := h.spec.1
    rw [he,span] at hv;omega
  generalize he : route (x i) k = T at h₀
  cases T with
  | nil => contradiction
  | cons z T =>
    have hs := h.spec.1
    rw [he,span] at hs
    rw [cutC,product,he,off]
    apply geom_degree
    rw [map_mul]
    apply natDegree_mul_le.trans
    have := off_degree T
    have := z.P_degree
    omega

theorem small_minor (hd : ∀ i,(Y i).natDegree ≤ k-1)
    (hZ : ∀ i,(Z i).natDegree ≤ 0) (b c a : Fin 3) :
    ((Z b-Z a)*(Y c-Y a)-(Z c-Z a)*(Y b-Y a)).natDegree ≤ k-1 := by
  have he (i t) : ((Z i-Z a)*(Y t-Y a)).natDegree ≤ k-1 :=
    natDegree_mul_le.trans ((Nat.add_le_add
      ((natDegree_sub_le ..).trans (max_le (hZ i) (hZ a)))
      ((natDegree_sub_le ..).trans (max_le (hd t) (hd a)))).trans (by omega))
  exact (natDegree_sub_le ..).trans (max_le (he _ _) (he _ _))

theorem dot3_comm (Y F : TripleSeries) : dot3 Y F=dot3 F Y := by
  rw [dot3,dot3];exact sum_congr rfl fun i _ => mul_comm .. 

theorem margin_bound {a b c : Fin 3} {κ α : ℕ} (ho : Order3 a b c)
    (ht : ∑ i,F i=0) (hy : dot3 F Y=0) (hm : Hit (σ+κ) (phi F F'))
    (hh : Hit α (Y c-Y a)) (hf : Hit σ (F b)) (hd : ∀ i,(Y i).natDegree ≤ k-1) :
    α+κ ≤ k-1 := by
  have hs := hm.mul hh
  rw [show σ+κ+α=σ+(α+κ) by omega,phi,project_minor ho ht hy] at hs
  have he := hf.factor hs
  exact he.degree.trans (small_minor hd (Z:=iso F') (fun _ => by simp [iso]) b c a)

variable (p₀ : Probe a s c k w H J d e δ σ l h u v x y W P)
variable {α β κ : ℕ}
include p₀

theorem Probe.gap_entry (i : Fin 3) (hh : Hit σ (gapE a (J+δ) x y i)) :
    Hit σ (gapJ J δ x y i) :=
  unit_hit (cutC_zero x J i) (hh.congr ((p₀.jump i).mono (by have := p₀.stop;omega)))

theorem Probe.first_margin (h : Stage a k J d e α β x) (hj : J=k)
    (hκ : κ<α) (hm : Hit (σ+κ) (phi (gapE a (J+δ) x y) F')) :
    α+κ<k := by
  obtain ⟨b,t,i,h₀⟩ := h.test3 p₀ le_rfl
  have hs := h₀.toSpacing.transfer h.leading h.high
  have hv := margin_bound (k:=J) h₀.toOrder3 p₀.zero_sum ((dot3_comm ..).trans (p₀.weighted_zero hj)) (p₀.project h hκ hm)
    hs.far (p₀.gap_entry t h₀.second) (fun i =>
      mark_degree (x:=x) i (p₀.present_J _ (p₀.left_mem i)) (p₀.positive.trans_le p₀.endpoint))
  exact hv.trans_lt (by have := p₀.positive;omega)

end StanleyM3.Cross
