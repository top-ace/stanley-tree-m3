module
public import StanleyM3.Cross.RootJets

/-! Lifting a normalized coefficient in a shifted weight band. -/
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

variable {g : ℕ} {t : Fin m}
variable (q : Edge a m s c k w H j g l h u v x y)


theorem Band.shift (hf : Band d a F) (ha : Pure n A) : Band (n+d) a (A*F) := by
  obtain ⟨h₁,h₂⟩ := hf
  rw [Band,map_mul]
  refine ⟨((Pairing.weight_pure ha).low.vanish_mul h₁).mono (by omega),
    natDegree_mul_le.trans ?_⟩
  rw [ha]
  exact (Nat.add_le_add (natDegree_C_mul_X_pow_le ..) h₂).trans (by omega)

theorem Band.part (hf : Band d a F) (n : ℕ) (D : ℕ → ℕ) : Band d a (part D n F) :=
  ⟨part_interval _ _ hf.1,part_upper _ _ hf.2⟩

theorem normalized_low {i : ℕ} (ha : k < a) (hk : 0 < k) (hf : Band d a F)
    (hA : Pure n A) (hB : Pure i B) (hxA : pderiv a A=0) (hxB : pderiv a B=0)
    (hl : n+d < i+r*(a-k)+(a-k)) (hh : i+r*(a-k) ≤ n+d)
    (he : A * restriction a k w F = B * p (a-k)^r) :
    A * part (freePrice a k) w F = -(B*p (a-k)^r*(p a+p (a-k))) := by
  have hb := pure_mul hB (pure_mark r (a-k))
  have hz : Band (n+d) a (B*p (a-k)^r*(p a+p (a-k))) := by
    rw [mul_add]
    exact (Band.of_pure (pure_mul hb (wt_p a)) (by omega) (by omega)).add
      (Band.of_pure (pure_mul hb (wt_p (a-k))) hl (by omega))
  apply ((hf.part w (freePrice a k)).shift hA).unique hz.neg (by omega : 0<a-k) (by omega)
  rw [map_mul,HighCol.fixed hxA,← show restriction a k w F =
    subst a (-(1+p (a-k))) (part (freePrice a k) w F) from rfl,he,map_neg,
    map_mul,map_mul,map_pow,map_add,HighCol.fixed hxB,subst_ne _ (show a-k≠a by omega),subst_at]
  ring

theorem pure_number (n : ℕ) : Pure 0 (n:R) := by simp [Pure]

theorem squared (hh : Pure n F) : Pure (n+n) (F^2) := by rw [sq];exact pure_mul hh hh

include q

theorem Edge.head_regular (b t : Fin m) :
    Pure H (fixedR a k H x b t) ∧ Pure (H-g) (fixedS a j H g x b t) ∧
      Pure w (rowLead k x y b) :=
  ⟨layer_pure ..,layer_pure ..,lead_pure q.toMixed q.paired q.account' b⟩

theorem Edge.head_fixed (b t : Fin m) {d : ℕ} (hd : a-k ≤ d) (he : d=a ∨ d=a-k) :
    pderiv d (fixedR a k H x b t)=0 ∧ pderiv d (fixedS a j H g x b t)=0 ∧
      pderiv d (rowLead k x y b)=0 := by
  obtain ⟨hR,hS,hT⟩ := q.head_regular b t
  have hh := q.half
  have hp := q.hlt
  refine ⟨pure_fixed hR (by omega),pure_fixed hS (by omega),?_⟩
  rcases he with rfl|rfl
  · exact pure_fixed hT q.aw
  exact lead_pd q.toMixed q.paired b

theorem Edge.d1_pure (b t : Fin m) : Pure (H-g+w) (D1 a j H g k x y b t) := by
  obtain ⟨_,hS,hT⟩ := q.head_regular b t
  simpa only [Nat.zero_add,D1] using pure_mul (pure_mul (pure_number (m-1)) hS) hT

theorem Edge.d2_pure (b t : Fin m) : Pure ((H-g)+(H-g)+w) (D2 a j H g k x y b t) := by
  obtain ⟨_,hS,hT⟩ := q.head_regular b t
  simpa only [Nat.zero_add,D2] using pure_mul (pure_mul
    (pure_mul (pure_number (m-1)) (pure_number (m-2))) (squared hS)) hT

theorem Edge.der_fixed (b t : Fin m) {d : ℕ} (he : d=a ∨ d=a-k) :
    pderiv d (D1 a j H g k x y b t)=0 ∧ pderiv d (D2 a j H g k x y b t)=0 := by
  obtain ⟨_,hS,hT⟩ := q.head_fixed b t (by omega) he
  simp [D1,D2,sq,hS,hT]


theorem Edge.lift1 (ht : t ≠ b) :
    fixedR a k H x b t * part (freePrice a k) (w-g) (pderiv (a-j) (core l h)) =
      -(D1 a j H g k x y b t*p (a-k)^(m-2)*(p a+p (a-k))) := by
  have hk := q.half
  have hm := q.three
  have hj := q.half_j
  have hg := q.reduce.trans q.hlt
  have hr := q.reduce
  have hh := q.threshold
  have hw := q.roomy
  have ha : (m-2)*(a-k)+(m-2)*k+a=(m-1)*a := by
    rw [← Nat.left_distrib,Nat.sub_add_cancel (by omega),← Nat.succ_mul,
      show (m-2).succ=m-1 by omega]
  have hy : (m-2)*k+2*k=m*k := by rw [← Nat.right_distrib,show m-2+2=m by omega]
  exact normalized_low (by omega) q.positive (q.derivative_band (Nat.sub_le a j))
    (q.head_regular b t).1 (q.d1_pure b t)
    (q.head_fixed b t (Nat.sub_le a k) (.inl rfl)).1 (q.der_fixed b t (.inl rfl)).1
    (by omega) (by omega) (q.first_root ht)

theorem Edge.lift2 (ht : t ≠ b) :
    fixedR a k H x b t^2 * part (freePrice a k) (w-(g+g))
      (pderiv (a-j) (pderiv (a-j) (core l h))) =
      -(D2 a j H g k x y b t*p (a-k)^(m-3)*(p a+p (a-k))) := by
  have hk := q.half
  have hm := q.three
  have hj := q.half_j
  have hp := q.later
  have hg := q.reduce.trans q.hlt
  have hr := q.reduce
  have hh := q.threshold
  have hw := q.roomy
  have ha : (m-3)*(a-k)+(m-3)*k+2*a=(m-1)*a := by
    rw [← Nat.left_distrib,Nat.sub_add_cancel (by omega),← Nat.right_distrib,
      show m-3+2=m-1 by omega]
  have hy : (m-2)*k+2*k=m*k := by rw [← Nat.right_distrib,show m-2+2=m by omega]
  have hz : (m-3)*k+k=(m-2)*k := by rw [← Nat.succ_mul,show (m-3).succ=m-2 by omega]
  exact normalized_low (by omega) q.positive q.band2
    (squared (q.head_regular b t).1) (q.d2_pure b t)
    (by rw [sq,pderiv_mul,(q.head_fixed b t (Nat.sub_le a k) (.inl rfl)).1];ring)
    (q.der_fixed b t (.inl rfl)).2 (by omega) (by omega) (q.second_root ht)

end StanleyM3.Cross
