module
public import StanleyM3.Cross.Reverse3

/-! The reciprocal condition at the last paired position, including the possible highest-layer correction at k. -/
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
variable (p₀ : Probe a s c k w H J d e δ σ l h u v x y W P)

theorem reciprocal_center {Y F : TripleSeries} {n r : ℕ}
    (hf : Low3 n F) (hc : ∀ i,Close r (Y i) (Y 0)) (hs : X^(n+r) ∣ ∑ i,F i) :
    X^(n+r) ∣ singleRow F Y := by
  have h₀ (i j t : Fin 3) : Close (n+r) (F i*Y j*Y t) (F i*Y 0*Y 0) := by
    rw [Close,mul_assoc,mul_assoc,← mul_sub]
    exact times_low (hf i) ((hc j).mul (hc t))
  apply (((h₀ 0 1 2).add (h₀ 1 2 0)).add (h₀ 2 0 1)).dvd
  rw [← add_mul,← add_mul,← add_mul,← add_mul,← Fin.sum_univ_three]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hs _) _

theorem reciprocal_linear (F G Y : TripleSeries) :
    singleRow (F-G) Y = singleRow F Y-singleRow G Y := by
  simp only [singleRow,triple,Pi.sub_apply];ring

theorem degree_sum {G : TripleSeries} {r n : ℕ}
    (h : ∀ i,(G i).natDegree≤r) (h' : ∀ i,(F i).natDegree≤n) :
    (dot3 G F).natDegree≤r+n :=
  vec_degree (U:=fun i => G i*F i) (fun i =>
    natDegree_mul_le.trans (Nat.add_le_add (h i) (h' i)))

include p₀

theorem Probe.weighted_zero (he : J=k) : dot3 (cutC J x) (gapJ J δ x y)=0 := by
  have hh := Close.sum univ (fun i _ => p₀.jump i)
  have hd := p₀.short_delta
  have h₁ := hh.symm.dvd (mono_dvd p₀.total (by omega : J+δ ≤ σ+2*k))
  have h₂ := degree_sum (G:=cutC J x) (fun i =>
    geom_degree (trunk_degree (p₀.present_J _ (p₀.left_mem i)))) p₀.gap_degree
  exact low_degree h₁ (h₂.trans_lt (by have := p₀.distance;omega))

theorem Probe.last_reciprocal {u' r' : ℕ} (hr : r'<k) (hu : u'≤r')
    (hc : ∀ i,Close u' (cutC J x i) (cutC J x 0)) :
    X^(σ+(u'+r')+1) ∣ singleRow (gapE a (J+δ) x y) (cutC J x) := by
  let A := fun i => cutC J x i*gapJ J δ x y i
  have he : singleRow A (cutC J x)=0 := by
    unfold A
    rw [reciprocal_sum,p₀.zero_sum,mul_zero]
  rcases p₀.endpoint.eq_or_lt with hh|hh
  · let F := gapE a (J+δ) x y - A
    have hf : Low3 (σ+r'+1) F := by
      intro i
      exact mono_dvd (p₀.jump i) (by have := p₀.stop;omega)
    have hs : X^(σ+r'+1+u') ∣ ∑ i,F i := by
      simp only [F,Pi.sub_apply,sum_sub_distrib,A]
      rw [← dot3,p₀.weighted_zero hh.symm,sub_zero]
      exact mono_dvd p₀.total (by omega)
    have h₀ := reciprocal_center hf hc hs
    rw [show σ+r'+1+u'=σ+(u'+r')+1 by omega,reciprocal_linear,he,sub_zero] at h₀
    exact h₀
  rw [show gapE a (J+δ) x y=A from funext (p₀.leading_jump hh),he]
  exact dvd_zero _

end StanleyM3.Cross
