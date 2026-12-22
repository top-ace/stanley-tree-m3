module
public import StanleyM3.HFT.BranchRoots
public import StanleyM3.HFT.DirectionClasses
@[expose] public section
noncomputable section
open Polynomial IntermediateField
namespace StanleyM3.HFT.WeightFace
open Branch Place
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {p q j k d r : ℕ} {s : Finset (ℕ × ℕ)} {c : ℕ × ℕ → K}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {t u y a : E}

variable {M D : ℕ}

/-- All roots of the direction equation in an algebraic closure, and
two witnesses from different full-degree conjugacy classes. -/
def RootDegrees (K : Type) [Field K] [Algebra K E] (c₀ : E) (M D : ℕ) :=
  (∀ x : E, 1 + c₀*x^M = 0 → (minpoly K x).natDegree ≤ D) ∧
    ∃ x y : E, 1 + c₀*x^M = 0 ∧ 1 + c₀*y^M = 0 ∧
      (minpoly K x).natDegree = D ∧ (minpoly K y).natDegree = D ∧
      minpoly K x ≠ minpoly K y

theorem power_classes [CharZero K] [IsAlgClosure K E] [CharZero E]
    (hc : Cyclotomic K) (hp : 0 < p) (hq : 0 < q) (hj : 2*j < r) (hk : k*j < r)
    (hM : M = r / Nat.gcd r p) (hD : D = min (k/q) ((j-1)/p))
    {c₀ : E} (hn : c₀ ≠ 0)
    (hupper : ∀ a : E, a^r = -c₀ → (minpoly K ((a^p)⁻¹)).natDegree ≤ D) :
    q = 1 ∧ r = M*p ∧ Direction M D k p j ∧ RootDegrees K c₀ M D := by
  let _ : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  have hr : 0 < r := by omega
  have hg := Nat.gcd_pos_of_pos_left p hr
  have hm : 0 < M := by
    rw [hM]
    exact Nat.div_pos (Nat.le_of_dvd hr (Nat.gcd_dvd_left r p)) hg
  let : NeZero M := ⟨hm.ne'⟩
  let : NeZero r := ⟨hr.ne'⟩
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (-c₀) hr
  have hbn : b ≠ 0 := by
    intro h
    rw [h,zero_pow hr.ne'] at hb
    exact (neg_ne_zero.mpr hn) hb.symm
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E r
  let η := (ζ^p)⁻¹
  let z := (b^p)⁻¹
  have hη : IsPrimitiveRoot η M := by rw [hM]; exact (hζ.pow_div_gcd p hg.ne').inv
  have hz : z ≠ 0 := inv_ne_zero (pow_ne_zero _ hbn)
  have hu (i : ZMod M) : (minpoly K (Galois.val z η i)).natDegree ≤ D := by
    have he : (b*ζ^i.val)^r = -c₀ := by
      rw [mul_pow,hb,pow_right_comm ζ,hζ.pow_eq_one,one_pow,mul_one]
    have hh := hupper _ he
    rw [mul_pow,pow_right_comm ζ,mul_inv,← inv_pow (ζ^p)] at hh
    exact hh
  obtain ⟨i,hi⟩ := Galois.degree_orbit K hη hz (hc _ hm)
  have hh := hi.trans (Nat.mul_le_mul_left _ (hu i))
  have hφ : M.totient ≤ D ∨ 8 ∣ M ∧ M.totient ≤ 2*D := by
    unfold Affine.loss at hh
    split at hh
    · exact Or.inr ⟨by assumption,hh⟩
    exact Or.inl (by simpa using hh)
  obtain ⟨hq',hr',hd⟩ := directions hp hq hj hk hM hD hφ
  obtain ⟨i₁,i₂,hi₁,hi₂,hne⟩ := two_classes K hd hη hz (hc _ hm) hu
  have hrz (i : ZMod M) : 1+c₀*(Galois.val z η i)^M = 0 := by
    rw [Galois.val,mul_pow,pow_right_comm η,hη.pow_eq_one,one_pow,mul_one]
    unfold z
    rw [inv_pow,← pow_mul,mul_comm p,← hr',hb,inv_neg,mul_neg,mul_inv_cancel₀ hn,add_neg_cancel]
  refine ⟨hq',hr',hd,?_,_,_,hrz i₁,hrz i₂,hi₁,hi₂,hne⟩
  intro x hx
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq x⁻¹ hp
  have he : a^r = -c₀ := by
    rw [hr',mul_comm,pow_mul,ha,inv_pow]
    have he' : -c₀ * x^M = 1 := by rw [neg_mul,eq_neg_of_add_eq_zero_right hx,neg_neg]
    exact (eq_inv_of_mul_eq_one_left he').symm
  simpa only [ha,inv_inv] using hupper _ he
open RTree

theorem count_bound (j : ℕ) (l : Multiset RTree) : count j l * j ≤ total l := by
  induction l using Multiset.induction_on with
  | empty => simp [count]
  | cons x l ih =>
    rw [total_cons]
    simp only [count,Multiset.map_cons,Multiset.sum_cons,add_mul] at ih ⊢
    split <;> simp_all
    omega

end StanleyM3.HFT.WeightFace

namespace StanleyM3.HFT
open WeightFace Branch
variable {E : Type} [Field E] [IsAlgClosed E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {p q r j k M D : ℕ} {y : E}
open RTree Unused High
variable [CharZero E] {π : R →+* E} {X₀ X₁ Z : RTree}
variable {l m : Multiset RTree}

/-- Lemma on possible directions. We specify a chosen place at infinity
by u = y^p, w(y) > 1 and the leading-term inequality for the constant
coefficient of D. The scale and common child count are inputs. -/
theorem directions_at_infinity (d : Data π r j l m) (hx : X₀ ∈ l+m)
    (hmax : ∀ x ∈ l+m, x.order = r ∧ count j x.children = k)
    (hj : 2*j < r) (hp : 0 < p) (hq : 0 < q) (hco : p.Coprime q) (hs : p < q*j)
    (hw : Place.Base (lower π (j-1)) w) (hy : 1 < w y) (hu : π (StanleyM3.p j) = y^p)
    {c₀ : algebraicClosure (lower π (j-1)) E} (hn : c₀ ≠ 0)
    (hb : w (π X₀.U - (c₀ : E)*y^(q*r)) < w y^(q*r))
    (hM : M = r / Nat.gcd r p) (hD : D = min (k/q) ((j-1)/p)) :
    q = 1 ∧ r = M*p ∧ Direction M D k p j ∧ RootDegrees (lower π (j-1)) c₀ M D := by
  obtain ⟨ho,hk⟩ := hmax _ hx
  have hkj : k*j < r := by
    have he := order_node X₀.children
    rw [node_children,ho] at he
    have hw' := count_bound j X₀.children
    rw [hk] at hw'
    omega
  let H := algebraicClosure (lower π (j-1)) E
  have hc := lower_cyclotomic d.ind ((Nat.sub_le j 1).trans_lt d.lt)
  refine power_classes hc hp hq hj hkj hM hD hn ?_
  intro a ha
  have han : a ≠ 0 := by
    intro e
    rw [e,zero_pow (by omega : r ≠ 0)] at ha
    exact (neg_ne_zero.mpr hn) ha.symm
  rw [← minpoly.algHom_eq H.val H.val.injective _,map_inv₀,map_pow,hD]
  have he : (H.val a)^r = -H.val c₀ := by rw [← map_pow,ha,map_neg]
  exact upper_degree d hx hmax hp hq hco hs hw hy hu (mem_algebraicClosure_iff.mp a.property)
    ((map_ne_zero_iff H.val H.val.injective).mpr han) he hb
end StanleyM3.HFT
