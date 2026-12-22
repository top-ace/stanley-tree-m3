module
public import StanleyM3.HFT.ProfileMinors
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Profiles
open PowerSeries RTree IntegralTree
variable {A B : Type} [CommRing A] [CommRing B]
variable {x y z : RTree} {r i n : ℕ}

open Unused
theorem cut_strict (x : RTree) : cut (x.order-1) x.P = x.P := by
  rw [P_eq,map_multiset_prod,Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro y hy
  have h := Nat.le_sub_one_of_lt (child_lt hy)
  change cut (x.order-1) y.Q = y.Q
  rw [Q_eq,map_add,cut_P y h,U,cut_complete (cut_P y h) h]

theorem entries_low (v : Bool) (x : RTree) (i : ℕ) :
    cut (x.order-1) (embed (entries v x i)) = embed (entries v x i) := by
  let φ := (cut (x.order-1)).toRingHom
  have h : φ ∘ (embed ∘ parts x) = embed ∘ parts x := by
    funext i
    simp only [Function.comp_apply,embed_parts,layer]
    rw [← Polynomial.coeff_map]
    have he : (wt x.P).map φ = wt x.P := (cut_wt x.P).symm.trans (congrArg wt (cut_strict x))
    rw [he]
  cases v
  · exact congrFun h i
  change φ (embed (invSeq _ _)) = embed (invSeq _ _)
  rw [inv_natural,inv_natural φ,h]

abbrev incl := algebraMap R (FractionRing R)
abbrev K (b : ℕ) := lower incl (b-1)

/-- Profiles with exactly the coordinates 1,...,b-1, over ℚ(p₁,...,p_{b-1}). -/
def vector (v : Bool) (b : ℕ) (x : RTree) (hx : x.order = b) :
    Set.Ico 1 b → K b := fun i =>
  ⟨incl (embed (entries v x i)),by
    have h := low_mem incl (x.order-1) (embed (entries v x i))
    rw [entries_low,hx] at h
    exact h⟩

theorem component (v : Bool) (hx : x.order = n) (i : Set.Ico 1 n) :
    (vector v n x hx i : FractionRing R) =
      incl (if v then coeff i ((wt x.P : R⟦X⟧).invOfUnit 1) else layer x.P i) :=
  congrArg incl (embed_entries v x i)

theorem minor_zero {ι L : Type} [Field L] {a b c : ι → L}
    (h : Collinear L ({a,b,c} : Set (ι → L))) (i j : ι) :
    (b i-a i)*(c j-a j) = (c i-a i)*(b j-a j) := by
  obtain ⟨p,v,h⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
  obtain ⟨r,hr⟩ := h a (by simp)
  obtain ⟨s,hs⟩ := h b (by simp)
  obtain ⟨t,ht⟩ := h c (by simp)
  rw [hr,hs,ht]
  simp only [vadd_eq_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem not_collinear (v : Bool) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x.order = n) (hy : y.order = n) (hz : z.order = n) :
    ¬Collinear (K n) ({vector v n x hx,vector v n y hy,vector v n z hz} : Set (Set.Ico 1 n → K n)) := by
  subst n
  intro h
  obtain ⟨i,j,hn⟩ := nonzero_minor v hxy hxz hyz hy.symm hz.symm
  have hh := congrArg (K x.order).val (minor_zero h i j)
  simp only [map_mul,map_sub] at hh
  apply hn
  apply injective
  apply IsFractionRing.injective R (FractionRing R)
  simp only [map_mul,map_sub]
  exact hh

end StanleyM3.HFT.Profiles

namespace StanleyM3.HFT
open Profiles

/-- Corollary 3.17. The two choices of vector are identified with the
ordinary weight profile and the truncated formal inverse by component. -/
theorem noncol {x y z : RTree} {b : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x.order = b) (hy : y.order = b) (hz : z.order = b) :
    ¬Collinear (K b) ({vector false b x hx,vector false b y hy,vector false b z hz} :
      Set (Set.Ico 1 b → K b)) ∧
    ¬Collinear (K b) ({vector true b x hx,vector true b y hy,vector true b z hz} :
      Set (Set.Ico 1 b → K b)) :=
  ⟨not_collinear false hxy hxz hyz hx hy hz, not_collinear true hxy hxz hyz hx hy hz⟩

end StanleyM3.HFT
