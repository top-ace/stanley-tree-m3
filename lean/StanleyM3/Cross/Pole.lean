module
public import StanleyM3.Cross.Reciprocal

/-! Variable contact orders in a divided difference. Multiplication by Xⁿ
puts every summand at the same lower bound. Exactly the terms at contact n
contribute to its coefficient there. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

variable {a m s c k w i j n e r : ℕ} {l h u v t : Multiset RTree} {x y z : RTree}
variable {A B F G : R}

variable {α : Type} {f : α → R[X]} {d : α → ℕ} {g : α → R}
  {S L H U : Multiset α} {b z' : α}

theorem at_pow (h : i ≤ n) : At (X^n) i (if i=n then (1:R) else 0) :=
  ⟨pow_dvd_pow _ h,by rw [coeff_X_pow]⟩

theorem divided_initial
    (hs : ∀ y ∈ S, d y ≤ n ∧ g y ≠ 0 ∧ pderiv r (g y) = 0 ∧
      At (f y-f b) (d y) (p r*g y) ∧ At (f y-f z') (d y) (p r*g y)) :
    ∃ (D : ℕ) (A B T : R), A ≠ 0 ∧ pderiv r A = 0 ∧ pderiv r B = 0 ∧
      liftR B = liftR A * invSum S d g n ∧
      At (cross f S b) D (p r ^ S.card * A) ∧
      At (cross f S z') D (p r ^ S.card * A) ∧
      At (X^n * tangent f S b z') D T ∧ p r*T = p r ^ S.card * B := by
  induction S using Multiset.induction_on with
  | empty =>
    refine ⟨0,1,0,0,one_ne_zero,by simp,by simp,by simp [invSum],?_⟩
    simp [cross,tangent,HighCol.factors]
    exact ⟨⟨by simp,by simp⟩,⟨by simp,by simp⟩⟩
  | @cons y S ih =>
    obtain ⟨D,A,B,T,hA,ha,hb,he,h₁,h₂,h₃,hT⟩ :=
      ih (fun i hi => hs _ (Multiset.mem_cons_of_mem hi))
    obtain ⟨hn,hg,hg',hy,hz⟩ := hs y (Multiset.mem_cons_self ..)
    let δ := if d y = n then (1:R) else 0
    have hδ : pderiv r δ = 0 := by unfold δ; split <;> simp
    refine ⟨d y+D,g y*A,g y*B + δ*A, p r*g y*T+δ*(p r ^ S.card*A),
      mul_ne_zero hg hA,by rw [pderiv_mul,hg',ha,zero_mul,mul_zero,add_zero],
      by rw [map_add,pderiv_mul,pderiv_mul,hg',ha,hb,hδ]; simp,?_,?_,?_,?_,?_⟩
    · have hv : invSum (y ::ₘ S) d g n =
          (if d y=n then (liftR (g y))⁻¹ else 0) + invSum S d g n := by
        rw [invSum,Multiset.map_cons,Multiset.sum_cons]; rfl
      rw [map_add,map_mul,map_mul,map_mul,he,hv]
      unfold δ
      by_cases hh : d y=n
      · rw [ite_eq_left hh,ite_eq_left hh,map_one,mul_add,mul_right_comm _ (liftR A),
          mul_inv_cancel₀ (lift_ne hg)]
        ring
      rw [ite_eq_right hh,ite_eq_right hh,map_zero]; ring
    · rw [HighCol.cross_cons,Multiset.card_cons,pow_succ',mul_mul_mul_comm]
      exact hy.mul h₁
    · rw [HighCol.cross_cons,Multiset.card_cons,pow_succ',mul_mul_mul_comm]
      exact hz.mul h₂
    · rw [HighCol.tangent_cons,mul_add,mul_left_comm (X^n)]
      exact (hy.mul h₃).add ((at_pow hn).mul h₂)
    rw [Multiset.card_cons,pow_succ']
    linear_combination p r*g y*hT

theorem lost_factor {V W T P : R[X]} {D : ℕ} {Y : R} (hp : Prime A)
    (hu : At P D (A^i * F)) (hn : F ≠ 0)
    (ht : At T D B) (he : A*B = A^i*G) (hg : ¬A ∣ G)
    (hv : At V j Y) (hy : ¬A ∣ Y) (hd : X^(D+j+1) ∣ P*W + T*V) : False := by
  have hm := ht.mul hv
  have hl : X^(D+j) ∣ P*W := by
    have hd' := dvd_trans (pow_dvd_pow X (Nat.le_succ _)) hd
    exact (dvd_add_left hm.dvd).mp hd'
  have hu' := hu.factor_dvd (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hn) hl
  have hz := X_pow_dvd_iff.mp hd _ (Nat.lt_succ_self _)
  rw [coeff_add,hm.coeff] at hz
  have hdv : A^i ∣ B*Y := by
    apply (dvd_add_right (dvd_trans (dvd_mul_right _ _) hu')).mp
    rw [hz]
    exact dvd_zero _
  have hk := mul_dvd_mul_left A hdv
  rw [← mul_assoc A B,he,mul_comm A,mul_assoc (A^i) G] at hk
  exact ((hp.dvd_mul.mp ((mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp hk)).elim hg hy)

theorem pole (q : Rows f L H w) (hl : ∃ t, L = b ::ₘ z' ::ₘ t)
    (hh : H = S+U) (hn : 0 < n)
    (hs : ∀ y ∈ S, d y ≤ n ∧ g y ≠ 0 ∧ pderiv r (g y) = 0 ∧
      At (f y-f b) (d y) (p r*g y) ∧ At (f y-f z') (d y) (p r*g y))
    (hi : invSum S d g n ≠ 0) (hu : ¬p r ∣ (cross f U z').trailingCoeff) : False := by
  obtain ⟨t,hl⟩ := hl
  obtain ⟨D,A,B,T,hA,_,hb,he,h₁,h₂,h₃,hT⟩ := divided_initial hs
  have hB : B ≠ 0 := by
    intro e
    rw [e,map_zero] at he
    exact mul_ne_zero (lift_ne hA) hi he.symm
  have hp : z' ∈ L := by rw [hl]; simp
  have ho := q.order z' hp
  have hq := q.nonzero z' hp
  rw [hh,HighCol.cross_add] at ho hq
  rw [natTrailingDegree_mul (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq),
    h₂.order (mul_ne_zero (pow_ne_zero _ (zp _).ne_zero) hA)] at ho
  have hd := q.divided b z' t hl
  have hd' : X^(n+w) ∣ X^n * tangent f H b z' := by
    rw [pow_add]
    exact mul_dvd_mul_left _ hd
  rw [hh,HighCol.tangent_add,mul_add,mul_left_comm (X^n),← mul_assoc (X^n),
    ← ho] at hd'
  exact lost_factor (zp r) h₁ hA h₃ hT (not_dvd_z hb hB)
    (HighCol.at_order _) hu (W := X^n * tangent f U b z')
    (dvd_trans (pow_dvd_pow _ (by omega)) hd')

end StanleyM3.Cross
