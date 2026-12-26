module
public import StanleyM3.Disjoint.Order
public import StanleyM3.HighCol.Pole

/-! Test a direction by mapping its linear form to a polynomial
vanishing at the origin. The order of this projection counts the
opposite entries outside the current label. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset HighCol
open scoped Classical
variable {K : Type} [Field K] {ι : Type}
variable {f : ι → R[X]} {g : ι → K[X]} {l h t : Multiset ι} {x y z : ι}
variable {F G : K[X]} {D : R[X]} {n j w : ℕ} {a b : K} {π : R →+* K[X]}

structure Lead (F : K[X]) (n : ℕ) (a : K) : Prop where
  dvd : X^n ∣ F
  coeff : F.coeff n = a

theorem Lead.mul (hf : Lead F n a) (hg : Lead G j b) : Lead (F*G) (n+j) (a*b) := by
  obtain ⟨A,hA⟩ := hf.dvd
  obtain ⟨B,hB⟩ := hg.dvd
  refine ⟨by rw [pow_add]; exact mul_dvd_mul hf.dvd hg.dvd,?_⟩
  rw [← hf.coeff,← hg.coeff,hA,hB,mul_mul_mul_comm,← pow_add,coeff_X_pow_mul',
    coeff_X_pow_mul',coeff_X_pow_mul',ite_eq_left le_rfl,ite_eq_left le_rfl,
    ite_eq_left le_rfl,Nat.sub_self,Nat.sub_self,Nat.sub_self,Obstruction.mul_0]

theorem Lead.add (hf : Lead F n a) (hg : Lead G n b) : Lead (F+G) n (a+b) :=
  ⟨dvd_add hf.dvd hg.dvd,by rw [coeff_add,hf.coeff,hg.coeff]⟩

theorem Lead.neg (hf : Lead F n a) : Lead (-F) n (-a) :=
  ⟨dvd_neg.mpr hf.dvd, by rw [coeff_neg,hf.coeff]⟩

theorem Lead.order (hf : Lead F n a) (ha : a ≠ 0) : F.natTrailingDegree = n := by
  have hn : F ≠ 0 := fun he => ha (by rw [← hf.coeff,he,coeff_zero])
  refine le_antisymm (natTrailingDegree_le_of_ne_zero (hf.coeff.trans_ne ha)) ?_
  exact le_of_not_gt fun hh =>
    trailingCoeff_ne_zero.mpr hn (X_pow_dvd_iff.mp hf.dvd _ hh)

theorem Lead.zero (F : K[X]) : Lead F 0 (F.coeff 0) := ⟨by simp,rfl⟩

theorem Lead.shift (hf : Lead F n a) : Lead (X*F) (n+1) a := by
  refine ⟨by rw [pow_succ']; exact mul_dvd_mul (dvd_refl _) hf.dvd,?_⟩
  rw [coeff_X_mul,hf.coeff]

/-- The direction separating different labels has one simple zero.
Within one label, the projection of the actual leading factor is a unit. -/
structure Face (π : R →+* K[X]) (F : R[X]) (G : K[X]) : Prop where
  same : G = 0 → (π F.trailingCoeff).coeff 0 ≠ 0
  other : G ≠ 0 → 0 < G.natTrailingDegree ∧
    F.natTrailingDegree = G.natTrailingDegree ∧
    Lead (π F.trailingCoeff) 1 G.trailingCoeff

theorem Face.swap (h : Face π D G) : Face π (-D) (-G) := by
  constructor
  · intro he
    rw [trailingCoeff_neg,map_neg,coeff_neg,neg_ne_zero]
    exact h.same (neg_eq_zero.mp he)
  intro hn
  obtain ⟨hp,hh,he⟩ := h.other (neg_ne_zero.mp hn)
  rw [natTrailingDegree_neg,natTrailingDegree_neg,trailingCoeff_neg,map_neg,trailingCoeff_neg]
  exact ⟨hp,hh,he.neg⟩

def Faces (π : R →+* K[X]) (f : ι → R[X]) (g : ι → K[X]) (l h : Multiset ι) : Prop :=
  ∀ x ∈ l, ∀ y ∈ h, Face π (f y-f x) (g y-g x)

theorem Faces.swap (d : Faces π f g l h) : Faces π f g h l := by
  intro y hy x hx
  rw [← neg_sub,← neg_sub (g y)]
  exact (d x hx y hy).swap

theorem face_count (hd : ∀ y ∈ t, Face π (f y-f x) (g y-g x)) :
    (π (cross f t x).trailingCoeff).natTrailingDegree + (t.map g).count (g x) = t.card ∧
    π (cross f t x).trailingCoeff ≠ 0 := by
  induction t using Multiset.induction_on with
  | empty =>
    simp only [cross,Multiset.map_zero,Multiset.prod_zero,trailingCoeff_eq_coeff_zero
      (show (1:R[X]).coeff 0 ≠ 0 by simp)]
    simp
  | @cons y t ih =>
    obtain ⟨hh,hn⟩ := ih (fun y hy => hd _ (Multiset.mem_cons_of_mem hy))
    have he := hd _ (Multiset.mem_cons_self ..)
    rw [cross_cons,trailingCoeff_mul,map_mul,Multiset.map_cons,Multiset.card_cons]
    by_cases hs : g x = g y
    · have hu := he.same (sub_eq_zero.mpr hs.symm)
      have hz := (Lead.zero _).order hu
      have hv : π (f y-f x).trailingCoeff ≠ 0 := by
        intro ht; rw [ht,coeff_zero] at hu; exact hu rfl
      rw [natTrailingDegree_mul hv hn,hz,← hs,Multiset.count_cons_self]
      exact ⟨by omega,mul_ne_zero hv hn⟩
    have hu := (he.other (sub_ne_zero.mpr (Ne.symm hs))).2.2
    have hv : π (f y-f x).trailingCoeff ≠ 0 := by
      intro ht
      have hh := hu.coeff
      rw [ht,coeff_zero] at hh
      exact (trailingCoeff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hs))) hh.symm
    rw [natTrailingDegree_mul hv hn,hu.order (trailingCoeff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hs))),
      Multiset.count_cons_of_ne hs]
    exact ⟨by omega,mul_ne_zero hv hn⟩

theorem Faces.counts (d : Faces π f g l h) (q : Rows f l h w) (hx : x ∈ l) (hz : z ∈ l) :
    (h.map g).count (g x) = (h.map g).count (g z) := by
  have hh := (face_count (d x hx)).1
  rw [q.common x hx z hz] at hh
  exact add_left_cancel (hh.trans (face_count (d z hz)).1.symm)

theorem Faces.cover (d : Faces π f g l h) (q : Rows f l h w)
    (hx : x ∈ l) (hy : y ∈ h) (he : g x = g y) : l.map g ⊆ h.map g := by
  intro b hb
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hb
  apply Multiset.count_pos.mp
  rw [d.counts q hz hx,he]
  exact Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ hy)

end StanleyM3.Disjoint
