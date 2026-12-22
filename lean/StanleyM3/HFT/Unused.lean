module
public import StanleyM3.HFT.Descent
@[expose] public section
open Polynomial

noncomputable section
namespace StanleyM3.HFT.Unused
open RTree
variable {E : Type} [Field E] [CharZero E] {r j n h : ℕ} {π : R →+* E}

variable {s t : Multiset RTree} {x y : RTree}

/-- The translated variable exactly as in the paper. -/
def translated (r j : ℕ) (x : RTree) :=
  p r + ∑ i ∈ Finset.Ico (j+1) r, p i * layer x.P (r-i)

theorem core_coeff (ho : x.order = r) (hi : n ≤ r) :
    x.L.coeff n = layer x.P (r-n) := by
  rw [L,ho,coeff_reflect,revAt_le hi]; rfl

theorem translated_eq (ho : x.order = r) (hs : Short j x) (hj : j < r) :
    translated r j x = x.U - cut j x.U := by
  have e : x.U = ∑ i ∈ Finset.Ico 1 (r+1), p i * x.L.coeff i := by
    rw [U_range ho,show Finset.range r = Finset.Ico 0 r by ext; simp]
    simpa using (Finset.sum_Ico_reflect (fun i => p i * x.L.coeff i) 0
      (m := r) (n := r) (by omega))
  have he : x.U - cut j x.U = ∑ i ∈ Finset.Ico (j+1) (r+1), p i * x.L.coeff i := by
    rw [e,map_sum,← Finset.sum_sub_distrib]
    have hf : Finset.Ico (j+1) (r+1) =
        (Finset.Ico 1 (r+1)).filter (fun i => j < i) := by
      ext i
      simp only [Finset.mem_Ico,Finset.mem_filter]; omega
    rw [hf,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    rw [map_mul,cut_coeff hs]
    split
    · next h => rw [show cut j (p i) = 0 by simp [cut,p,h.not_ge],zero_mul,sub_zero]
    · next h => rw [cut_p hi'.1 (by omega),sub_self]
  rw [he,Finset.sum_Ico_succ_top hj,core_coeff ho le_rfl,Nat.sub_self,P_zero,mul_one,add_comm]
  unfold translated
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [core_coeff ho (Finset.mem_Ico.mp hi).2.le]

structure Conclusion (π : R →+* E) (r j : ℕ) (s t : Multiset RTree) : Prop where
  common_layers : ∀ x ∈ s+t, x.order = r → ∀ y ∈ s+t, y.order = r →
    ∀ b < r-j, layer x.P b = layer y.P b
  u_trans : Transcendental (lower π (j-1)) (π (p j))
  v_alg : ∀ x ∈ s+t, x.order = r → IsAlgebraic (lower π j) (π (translated r j x))

theorem conclude [IsAlgClosed E] (d : Data π r j s t) : Conclusion π r j s t := by
  have ha := common d
  refine ⟨?_, independent_variable d.ind d.pos d.lt,?_⟩
  · intro x hx ho y hy he b hb
    have e := ha y hy he x hx ho (r-b) (by omega)
    rwa [core_coeff ho (Nat.sub_le _ _),core_coeff he (Nat.sub_le _ _),
      Nat.sub_sub_self (by omega : b ≤ r)] at e
  · intro x hx ho
    have hl : Agree r (j+1) s t := fun a h1 h2 b h3 h4 i hi =>
      ha a h1 h2 b h3 h4 i (by omega)
    have hu := alg_max d (Nat.lt_succ_self j) d.lt hl hx ho
    rw [translated_eq ho (short_of_max d.toSizes hx ho le_rfl) d.lt,map_sub]
    exact hu.sub (isAlgebraic_algebraMap (coord π j x.U))

omit [CharZero E] in
theorem from_bags {f : R} (hf : Factor f r) (b : Bags f r s t) (hs : Sizes r j s t)
    (φ : Kf f r →+* E) (hinj : Function.Injective φ) :
    Data (φ.comp (toK f r)) r j s t where
  toSizes := hs
  disj := b.disjoint
  ind := independent_of_factor hf (by
    intro a
    rw [RingHom.comp_apply,← map_zero φ,hinj.eq_iff,hf.toK_zero])
  eq := by rw [← Polynomial.map_map,← Polynomial.map_map,b.product]

theorem char_zero {f : R} (hf : Factor f r) : CharZero (Kf f r) := by
  let _ := hf.base_domain
  exact RingHom.charZero_iff ((toK f r).comp (algebraMap ℚ R)).injective |>.mp inferInstance

end StanleyM3.HFT.Unused

namespace StanleyM3.HFT

/-- Paper §3, Lemma 'Unused indices'. We allow any upper bound j below
r for both smaller trees and children. Work in the algebraic closure
of the quotient field with its canonical embedding. -/
theorem unused {f : R} {r j : ℕ} {s t : Multiset RTree}
    (hf : Factor f r) (b : Bags f r s t) (hs : Unused.Sizes r j s t) :
    let _ := hf.base_domain
    let _ := Unused.char_zero hf
    let π := (algebraMap (Kf f r) (AlgebraicClosure (Kf f r))).comp (toK f r)
    Unused.Conclusion π r j s t := by
  let _ := hf.base_domain
  let _ := Unused.char_zero hf
  let φ := algebraMap (Kf f r) (AlgebraicClosure (Kf f r))
  exact Unused.conclude (Unused.from_bags hf b hs φ φ.injective)

end StanleyM3.HFT
