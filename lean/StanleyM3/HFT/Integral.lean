module
public import StanleyM3.HFT.Gauss
public import StanleyM3.HFT.Bezout
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.ComputeDegree

/-! Embed the integral lower-variable ring into the residue field.
The two maps from Low are kept separate: there is no reduction of a
rational function modulo 101. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HFT
open RTree Polynomial

abbrev Low (n : ℕ) := MvPolynomial (Fin n) ℤ
def inc (n : ℕ) : Low n →+* R :=
  (MvPolynomial.rename (R := ℚ) (fun i : Fin n => i.val + 1)).toRingHom.comp
    (MvPolynomial.map (Int.castRingHom ℚ))

theorem inc_var {n : ℕ} (i : Fin n) :
    inc n (MvPolynomial.X i) = p (i.val + 1) := by simp [inc,p]

theorem inc_injective (n : ℕ) : Function.Injective (inc n) :=
  (MvPolynomial.rename_injective (R := ℚ) (fun i : Fin n => i.val + 1)
    (fun _ _ e => Fin.ext (Nat.add_right_cancel e))).comp
    (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)

theorem inc_vars {n i : ℕ} (a : Low n) (h : i ∈ (inc n a).vars) :
    1 ≤ i ∧ i < n+1 := by
  obtain ⟨j,_,rfl⟩ := MvPolynomial.mem_vars_rename (fun j : Fin n => j.val + 1)
    (MvPolynomial.map (Int.castRingHom ℚ) a) h
  omega

theorem inc_below {n : ℕ} (a : Low n) : Below (n+1) (inc n a) := by
  intro φ hφ
  have e : MvPolynomial.aeval (fun i => φ (p i)) = φ :=
    MvPolynomial.algHom_ext fun i => MvPolynomial.aeval_X _ _
  conv_lhs => rw [← e]
  exact unchanged _ fun i hi => hφ i (inc_vars a hi).2

theorem low_injective {n : ℕ} {f : R} (hf : Factor f (n+1)) :
    Function.Injective ((toK f (n+1)).comp (inc n)) := by
  intro a b h
  rw [← sub_eq_zero, ← map_sub] at h
  change toK f (n+1) (inc n (a-b)) = 0 at h
  have hc : cut (n+1) (inc n (a-b)) = inc n (a-b) := by
    apply unchanged
    intro i hi
    have hi' := inc_vars _ hi
    simp [hi'.1,hi'.2.le]
  rw [hf.toK_zero,hc] at h
  exact sub_eq_zero.mp (inc_injective n ((hf.lower (inc_below _) h).trans
    (map_zero (inc n)).symm))

def sample (n : ℕ) : Low n →+* Cert.F :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (fun i =>
    if i.val = 0 then 2 else if i.val = 1 then 5 else 11)

theorem sample_var {n : ℕ} (i : Fin n) : sample n (MvPolynomial.X i) =
    if i.val = 0 then 2 else if i.val = 1 then 5 else 11 :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem Supplies.map {A B : Type} [CommRing A] [CommRing B] {d y b : A[X]}
    (h : Supplies d y b) (φ : A →+* B) :
    Supplies (d.map φ) (y.map φ) (b.map φ) := by
  rcases h with h|⟨v,e,he,hv⟩
  · exact Or.inl (map_dvd (mapRingHom φ) h)
  · refine Or.inr ⟨v.map φ,e,?_,map_dvd (mapRingHom φ) hv⟩
    rw [← Polynomial.map_sub, he, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

/-- Data for a single row, entirely independent of the hypothetical f. -/
structure Row (x : RTree) (n : ℕ) (l b : Polynomial (Low n)) (q i j : ℕ) : Prop where
  size : x.order = n+1
  core : l.map (inc n) = x.L
  monic : l.Monic
  deg : l.natDegree = n+1
  partners : ∀ y : RTree, y.order ≤ n+1 → y ≠ x → Supplies x.D y.D (b.map (inc n))
  bound : (derivative l * b).natDegree < (n+1)*(q+1)
  lead : (column (l.map (sample n)) ((derivative l * b).map (sample n)) i).coeff q ≠ 0
  cert : IsCoprime (column (l.map (sample n)) ((derivative l * b).map (sample n)) i)
    (column (l.map (sample n)) ((derivative l * b).map (sample n)) j)

theorem Row.exclude {x : RTree} {n q i j : ℕ} {l b : Polynomial (Low n)} (row : Row x n l b q i j)
    {f : R} (hf : Factor f (n+1)) {s t : Multiset RTree} (h : Bags f (n+1) s t)
    (hx : x ∈ s) : False := by
  let _ := hf.base_domain
  have ht := D_dvd_B (toK f (n+1)) hx (h.nonzero x row.size) h.product
    ((b.map (inc n)).map (toK f (n+1))) (fun y hy =>
      (row.partners y (h.bound y (Multiset.mem_add.mpr (.inr hy)))
        (fun ey => Multiset.disjoint_left.mp h.disjoint hx (ey ▸ hy))).map _)
  have hd : 0 < l.natDegree := by rw [row.deg]; omega
  apply exclude_gauss _ (low_injective hf) (sample n) row.monic hd (derivative l * b) q i j
    (by rw [row.deg]; exact row.bound) row.lead row.cert (toK f (n+1) x.U)
  rw [Polynomial.map_mul, ← derivative_map, ← Polynomial.map_map, ← Polynomial.map_map,
    row.core]
  rw [RTree.D_eq, Polynomial.map_add, Polynomial.map_C] at ht
  exact ht

end StanleyM3.HFT
