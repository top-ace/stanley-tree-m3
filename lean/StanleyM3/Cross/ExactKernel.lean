module
public import StanleyM3.Cross.Euler

/-! A nonzero homogeneous vector cannot annihilate the powers through
m−2 of the initial slope. The weight derivative would make every
difference ratio constant, contradicting ordinary noncollinearity. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

variable {L U V : Fin m → R} {t : Fin m}

theorem derivative_triangle (hm : 3 ≤ m) (hi : Function.Injective L)
    (hn : ∃ i,U i ≠ 0) (hp : ∀ i,Pure n (U i))
    (h₀ : ∀ j,j+1<m → ∑ i,U i*L i^j=0) (b t i : Fin m) :
    triangle L (weightDiff ∘ L) b t i=0 := by
  have hu (z) : U z ≠ 0 := by
    intro e
    obtain ⟨j,hj⟩ := hn
    exact hj (vanish_few (U:=U) hi (S:=univ.erase z) (L:=m-1) (by simp)
      (by intro a ha;simp at ha;rwa [ha]) (fun j hj => h₀ j (by omega)) j)
  by_cases hbt : b=t
  · subst t;simp [triangle]
  let D := weightDiff ∘ L
  let F (i) := U i*triangle L D b t i
  have hs : ∀ j<m-2,∑ i,F i*L i^j=0 := by
    intro j hj
    have hv := weighted_orthogonal hp (h₀ (j+1) (by omega))
    have ht : (∑ i,F i*L i^j) =
        (∑ i,U i*D i*L i^j)*(L t-L b) -
        (∑ i,U i*L i^j)*D b*(L t-L b) -
        ((∑ i,U i*L i^(j+1)) - (∑ i,U i*L i^j)*L b)*(D t-D b) := by
      simp only [sum_mul,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      unfold F triangle
      ring
    rw [ht,h₀ j (by omega),h₀ (j+1) (by omega),show ∑ i,U i*D i*L i^j=0 from hv]
    ring
  have hh (i) (hi : i ∉ (univ.erase b).erase t) : F i=0 := by
    simp at hi
    have : i=t ∨ i=b := by tauto
    rcases this with rfl|rfl <;> simp [F,triangle]
  exact (mul_eq_zero.mp (vanish_few (U:=F) hi (two_zeros hbt (by omega)).le hh hs i)).resolve_left (hu i)

theorem Opening.top_injective (q : Opening a m s c k w H l h u v x y) :
    Function.Injective (top a k x) := by
  intro i j he
  by_contra hn
  exact (q.top_contact hn).ne (sub_eq_zero.mpr he)

theorem Opening.no_ratio (q : Opening a m s c k w H l h u v x y)
    (he : ∀ b t i,triangle (top a k x) (weightDiff ∘ top a k x) b t i=0) : False := by
  obtain ⟨d,W,P,f⟩ := q.frames
  obtain ⟨b,t,hbt,hc⟩ := q.achieved
  obtain ⟨i,hib,hit⟩ := third_index q.three hbt
  have h₁ : Starts H (nodeAt a k x b t) := by rw [hc];exact q.top_contact hbt
  have h₂ : Agree H (nodeAt a k x b i) 0 := (q.top_contact hib.symm).1.mono (q.between hib.symm).1
  have h₃ : weightDiff (nodeAt a k x b i) * nodeAt a k x b t =
      weightDiff (nodeAt a k x b t) * nodeAt a k x b i := by
    have hh := he b t i
    simp only [triangle,Function.comp_apply,top] at hh
    rw [nodeAt,nodeAt,grad,grad,weight_sub,weight_sub]
    linear_combination hh
  have eq := euler_ratio h₁ h₂ h₃
  have h₄ := (aff_power (f.node q b i).symm (layer_pure (nodeAt a k x b t) H))
  rw [eq] at h₄
  have hv := h₄.trans (aff_power (f.node q b t) (layer_pure (nodeAt a k x b i) H))
  rw [mul_right_comm _ (off P),mul_right_comm _ (off P)] at hv
  exact plain_clash (f.size b) (f.size i) (f.size t) (f.inj.ne hib.symm) (f.inj.ne hbt)
    (f.inj.ne hit) h₁.2 (layer_pure ..) (layer_pure ..) (hv.cancel (off_start P))


theorem Opening.orthogonal_bound (q : Opening a m s c k w H l h u v x y)
    (hn : ∃ i,U i ≠ 0) (hp : ∀ i,Pure n (U i)) (hd : Dual j (top a k x) U) :
    j ≤ n+(m-2)*k := by
  by_contra! hh
  apply q.no_ratio
  apply derivative_triangle q.three q.top_injective hn hp
  intro t ht
  apply (hd t).eq_of_bound _ (by rw [map_zero,natDegree_zero];omega)
  rw [map_sum]
  refine (natDegree_sum_le_of_forall_le _ _ ?_).trans_lt hh
  intro i _
  rw [map_mul,map_pow,hp]
  apply natDegree_mul_le.trans
  rw [natDegree_pow]
  exact Nat.add_le_add (natDegree_C_mul_X_pow_le ..) (Nat.mul_le_mul (by omega) (q.top_degree _))

end StanleyM3.Cross
