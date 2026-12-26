module
public import StanleyM3.FiveDetails.Moments

/-! The shifted mark X = x + C(t) z as substitution before assigning costs. -/
@[expose] public section
noncomputable section
namespace StanleyM3.FiveDetails
open RTree Polynomial M3 Finset
open scoped Classical
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open Pairing (label Fr emb CostLow Op)
open Shared (Data Segment)
open Gamma (Frame Matching)
open Cross (Action freePrice Dual nodal)
open HighCol (At)
variable {a m s k w q j μ e n r d N L t i : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {b z p₀ t₀ i₀ : Fin m} {g : Data a m s k l h u}
variable {A B D' E F G : R} {U V : Fin m → R} {M : Op}


def offset (a k : ℕ) (x : Fin m → RTree) (b : Fin m) := slopeAt a k x b - nodes k x b
def shift (a k : ℕ) (B : R) := StanleyM3.p a - B * StanleyM3.p (a-k)
def transport (a k : ℕ) (B : R) : R →+* Fr[X] :=
  (Polynomial.mapRingHom emb).comp ((cost (freePrice a k)).toRingHom.comp
    (subst a (shift a k B)).toRingHom)

theorem transport_coeff (a k : ℕ) (B F : R) (i : ℕ) :
    (transport a k B F).coeff i=emb (part (freePrice a k) i (subst a (shift a k B) F)) :=
  coeff_map ..

theorem transport_low (hh : CostLow (freePrice a k) n F) (B : R) : X^n ∣ transport a k B F := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [transport_coeff,show part _ _ _=0 from
    X_pow_dvd_iff.mp (Cross.subst_low_cost (Cross.price_a ..) hh (shift a k B)) i hi,map_zero]

theorem transport_constant (h₁ : pderiv a F=0) (h₂ : pderiv (a-k) F=0) (B : R) :
    transport a k B F=liftF F := by
  change (cost _ (subst _ _ F)).map emb=_
  rw [HighCol.fixed h₁,freePrice,Cross.price_inactive h₁ h₂];rfl

theorem subst_comp (a : ℕ) (A B F : R) :
    subst a B (subst a A F)=subst a (subst a B A) F := by
  have hh : (subst a B).comp (subst a A)=subst a (subst a B A) := by
    apply MvPolynomial.algHom_ext
    intro i
    change subst a B (subst a A (StanleyM3.p i))=subst a _ (StanleyM3.p i)
    by_cases hi : i=a
    · subst i;rw [subst_at,subst_at]
    rw [subst_ne _ hi,subst_ne _ hi,subst_ne _ hi]
  exact DFunLike.congr_fun hh F

variable (p : Point g x y q w j)
include p

omit p in
theorem Point.node_fixed (_p : Point g x y q w j) (i : Fin m) :
    pderiv a (nodes k x i)=0 ∧ pderiv (a-k) (nodes k x i)=0 := by
  have hs := g.short
  have he : Pure k (nodes k x i) := layer_pure ..
  exact ⟨Cross.pure_fixed he (by omega),Cross.pure_fixed he (by omega)⟩

theorem Point.offset_fixed (i : Fin m) :
    pderiv a (offset a k x i)=0 ∧ pderiv (a-k) (offset a k x i)=0 := by
  simp only [offset,map_sub,(p.top_fixed i).1,(p.top_fixed i).2,
    (p.node_fixed i).1,(p.node_fixed i).2,sub_self,and_self]

theorem Point.offset_value (b : Fin m) {t : RTree} (ht : t ∈ l+h) :
    slope (a-k) t=offset a k x b+label k t := by
  obtain ⟨B,hB⟩ := g.common_slope
  rw [hB t ht,offset,slopeAt,hB _ (p.inL b),nodes,add_sub_cancel_right]

theorem Point.offset_zero (b : Fin m) : layer (offset a k x b) 0=1 := by
  have he := Gamma.slope_base g
  rw [p.offset_value b (by simp [g.mem]),Connected.layer_add,
    layer_pure_zero (show Pure k (label k g.base) from layer_pure ..) g.positive.ne,
    add_zero] at he
  exact he

theorem Point.shift_zero (b : Fin m) :
    (cost (freePrice a k) (shift a k (offset a k x b))).coeff 0=shift a k 1 := by
  have he : cost (freePrice a k) (offset a k x b)=wt (offset a k x b) :=
    Cross.price_inactive (p.offset_fixed b).1 (p.offset_fixed b).2 0
  rw [shift,map_sub,map_mul,he,cost_p,cost_p,p.price_z,Cross.price_a,pow_zero,
    mul_one,mul_one,coeff_sub,coeff_C_zero,coeff_mul_C]
  exact congrArg (fun t => StanleyM3.p a - t * StanleyM3.p (a-k)) (p.offset_zero b)

theorem Point.translate_part (b : Fin m) (hh : CostLow (freePrice a k) n F) :
    part (freePrice a k) n (subst a (shift a k (offset a k x b)) F)=
      subst a (shift a k 1) (part (freePrice a k) n F) := by
  refine Cross.eval_prefix (Cross.price_a ..) ?_ (p.shift_zero b) hh
  simp only [shift,map_sub,map_mul,map_one,cost_p,Cross.price_a,p.price_z,pow_zero,mul_one]

theorem Point.shift_eval (b : Fin m) (hh : CostLow (freePrice a k) n F) :
    subst a (-1) (part (freePrice a k) n (subst a (shift a k (offset a k x b)) F)) =
      markValue a k n F := by
  have ha : a-k≠a := by have := g.positive;have := g.short;omega
  rw [p.translate_part b hh,subst_comp,shift,one_mul,map_sub,subst_at,subst_ne _ ha,
    markValue,show (-1 : R)-StanleyM3.p (a-k) = -(1+StanleyM3.p (a-k)) by ring]

end StanleyM3.FiveDetails
