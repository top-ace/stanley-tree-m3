module
public import StanleyM3.HFT.Proximity
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.Branch
open Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {s t u v a b z : E} {j d r : ℕ} {A B : K[X]}

variable (H : IntermediateField K E) (σ : H ≃ₐ[K] H)

def Twin (H : IntermediateField K E) (σ : H ≃ₐ[K] H) (s x y : E) : Prop :=
  ∃ (N : H[X]) (Q : K[X]), aeval s Q ≠ 0 ∧
    x = aeval s N / aeval s Q ∧ y = aeval s (N.map σ.toRingEquiv.toRingHom) / aeval s Q

variable {H σ}

theorem Twin.add {x y x' y' : E} (h : Twin H σ s x y) (h' : Twin H σ s x' y') :
    Twin H σ s (x+x') (y+y') := by
  obtain ⟨P,Q,hq,rfl,rfl⟩ := h
  obtain ⟨T,U,hu,rfl,rfl⟩ := h'
  have eq : σ.toRingEquiv.toRingHom.comp (algebraMap K H) = algebraMap K H :=
    RingHom.ext (fun a => σ.commutes a)
  refine ⟨P * U.map (algebraMap K H) + T * Q.map (algebraMap K H), Q * U,
    by rw [map_mul]; exact mul_ne_zero hq hu,?_,?_⟩
  all_goals
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map,eq,
      map_add,map_mul,aeval_map_algebraMap]
    field_simp

theorem Twin.mul {x y x' y' : E} (h : Twin H σ s x y) (h' : Twin H σ s x' y') :
    Twin H σ s (x*x') (y*y') := by
  obtain ⟨P,Q,hq,rfl,rfl⟩ := h
  obtain ⟨T,U,hu,rfl,rfl⟩ := h'
  refine ⟨P*T,Q*U,by rw [map_mul]; exact mul_ne_zero hq hu,?_,?_⟩
  all_goals rw [div_mul_div_comm]; simp only [map_mul, Polynomial.map_mul]

theorem Twin.same (σ : H ≃ₐ[K] H) (x : K⟮s⟯) : Twin H σ s x.val x.val := by
  obtain ⟨P,Q,e⟩ := (mem_adjoin_simple_iff K _).mp x.property
  have eq : σ.toRingEquiv.toRingHom.comp (algebraMap K H) = algebraMap K H :=
    RingHom.ext (fun a => σ.commutes a)
  by_cases hq : aeval s Q = 0
  · rw [e,hq,div_zero]
    exact ⟨0,1,by simp,by simp,by simp⟩
  refine ⟨P.map (algebraMap K H),Q,hq,?_,?_⟩
  · rwa [aeval_map_algebraMap]
  rw [Polynomial.map_map,eq,aeval_map_algebraMap,e]

theorem Twin.eval (σ : H ≃ₐ[K] H) (z : H) (f : K⟮s⟯[X]) :
    Twin H σ s (aeval (z.val*s) f) (aeval ((σ z).val*s) f) := by
  have hz : Twin H σ s (z.val*s) ((σ z).val*s) := by
    refine ⟨C z * X,1,by simp,?_,?_⟩
    all_goals simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,map_mul,
      aeval_C,aeval_X,map_one,div_one]; rfl
  induction f using Polynomial.induction_on with
  | C a => rw [aeval_C,aeval_C]; exact Twin.same σ a
  | add f g hf hg => rw [map_add,map_add]; exact hf.add hg
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul _ _ X,map_mul _ _ X,aeval_X,aeval_X]
    exact ih.mul hz

theorem Twin.value (h : Twin H σ s a b) (hw : Place.Base H w) (hs : 1 < w s) :
    w a = w b := by
  obtain ⟨P,Q,_,rfl,rfl⟩ := h
  rw [map_div₀,map_div₀]
  by_cases hp : P = 0
  · simp [hp]
  have h₀ : P.map σ.toRingEquiv.toRingHom ≠ 0 := by
    exact fun e => hp (Polynomial.map_injective _ σ.injective (e.trans (Polynomial.map_zero _).symm))
  rw [hw.large hs hp,hw.large hs h₀,natDegree_map_eq_of_injective σ.injective]

def Cyclotomic (K : Type) [Field K] : Prop := ∀ m : ℕ, 0 < m → Irreducible (cyclotomic m K)

variable [CharZero K] [IsAlgClosed E]

theorem invert_value (hc : Cyclotomic K) (hw : Place.Base K w) (hs : 1 < w s)
    (hr : 0 < r) (hz : z^r = 1) (f : K⟮s⟯[X]) :
    w (aeval (z*s) f) = w (aeval (z⁻¹*s) f) := by
  let H := algebraicClosure K E
  have ha := IsAlgebraic.of_pow (R := K) (r := z) hr (by rw [hz]; exact isAlgebraic_one)
  let ξ : H := ⟨z,mem_algebraicClosure_iff.mpr ha⟩
  have hp := IsPrimitiveRoot.orderOf ξ
  have hd : 0 < orderOf ξ := Nat.pos_of_dvd_of_pos
    (hp.dvd_of_pow_eq_one r (Subtype.ext (by change z^r = 1; exact hz))) hr
  let : NeZero (orderOf ξ) := ⟨hd.ne'⟩
  have hcon : IsConjRoot K ξ⁻¹ ξ :=
    (hp.inv.minpoly_eq_cyclotomic_of_irreducible (hc _ hd)).symm.trans
      (hp.minpoly_eq_cyclotomic_of_irreducible (hc _ hd))
  obtain ⟨τ,hτ⟩ := hcon.exists_algEquiv
  have hbase : Place.Base H w :=
    fun e => trivial_alg hw (mem_algebraicClosure_iff.mp e.property)
  have he := (Twin.eval τ ξ f).value hbase hs
  rw [hτ] at he
  exact he

end StanleyM3.HFT.Branch
