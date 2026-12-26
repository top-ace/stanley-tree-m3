module
public import StanleyM3.Disjoint.TwoMoves

/-! Read a plane section of a leading product over the field ℚ(ξ).
Both the carrier label p₁ and the cost parameter t are independent
of the two direction parameters. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open HighCol (At)
variable {a m n i j s c k w e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}

abbrev K := FractionRing ℚ[X]
abbrev emb := algebraMap ℚ[X] K

theorem emb_inj : Function.Injective emb := IsFractionRing.injective ℚ[X] K
theorem emb_ne {f : ℚ[X]} (hf : f ≠ 0) : emb f ≠ 0 := (map_ne_zero_iff _ emb_inj).mpr hf

def plane (i j : ℕ) (Z V : K[X]) : R →+* K[X] :=
  MvPolynomial.eval₂Hom (C.comp (emb.comp C)) fun k =>
    if k=0 then C (emb X) else if k=1 then 1 else if k=i then Z else if k=j then V else 0

theorem plane_p (i j : ℕ) (Z V : K[X]) (k : ℕ) : plane i j Z V (p k) =
    if k=0 then C (emb X) else if k=1 then 1 else if k=i then Z else if k=j then V else 0 :=
  MvPolynomial.eval₂Hom_X' ..

theorem plane_scalar (i j : ℕ) (Z V : K[X]) (F : ℚ[X]) :
    plane i j Z V (decode F) = C (emb F) := by
  induction F using Polynomial.induction_on' with
  | add F G h k => rw [map_add,map_add,h,k,map_add,map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,decode_C,decode_X,map_mul,map_pow,plane_p,
      ite_eq_left rfl,map_mul,map_pow,map_mul,map_pow]
    have he : plane i j Z V (MvPolynomial.C a) = C (emb (C a)) := by simp [plane]
    rw [he]

theorem plane_stamp (i j : ℕ) (Z V : K[X]) (F : ℚ[X]) (n : ℕ) :
    plane i j Z V (stamp n F) = C (emb F) := by
  rw [stamp,map_mul,plane_scalar,map_pow,plane_p,ite_eq_right one_ne_zero,ite_eq_left rfl,
    one_pow,mul_one]

def Record.out (r : Record q) (e : ℕ) := plane (a-r.b) (a-(r.b+e))

theorem Record.projected (hb : LocalBudget a r.b e) (hp : 0 < e) (Z V : K[X])
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hn : n < k) :
    r.out e Z V ((r.dataAt e y - r.dataAt e x).coeff n) =
      Z * C (emb ((r.slope y-r.slope x).coeff n)) +
      V * C (emb ((r.B e y-r.B e x).coeff n)) +
      r.out e Z V Disjoint.half * V^2 * C (emb ((r.quad e y-r.quad e x).coeff n)) := by
  have := hb.outer
  have := r.b_pos
  have hi (i j : ℕ) (hh : 1 < j) (hlt : j < i) :
      plane i j Z V (p i) = Z ∧ plane i j Z V (p j) = V := by
    rw [plane_p,plane_p]
    split_ifs <;> first | omega | simp_all
  obtain ⟨h₁,h₂⟩ := hi (a-r.b) (a-(r.b+e)) (by omega) (by omega)
  rw [r.data_coeff hb hp hx hy hn]
  simp only [out,map_add,map_mul,map_pow,plane_stamp,h₁,h₂]

theorem Record.data_close (hb : LocalBudget a r.b e) (hp : 0 < e)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hn : n ≤ k)
    (hs : Close n (r.slope y) (r.slope x))
    (hv : Close n (r.B e y) (r.B e x))
    (hq : Close n (r.quad e y) (r.quad e x)) :
    Close n (r.dataAt e y) (r.dataAt e x) := by
  refine X_pow_dvd_iff.mpr fun j hj => ?_
  rw [r.data_coeff hb hp hx hy (by omega),X_pow_dvd_iff.mp hs _ hj,
    X_pow_dvd_iff.mp hv _ hj,X_pow_dvd_iff.mp hq _ hj]
  simp [stamp]

theorem lead_projection {K : Type} [Field K] {D : R[X]} {π : R →+* K[X]} {P : K[X]}
    (hd : X^n ∣ D) (he : π (D.coeff n) = P) (hn : P ≠ 0) :
    D.natTrailingDegree = n ∧ π D.trailingCoeff = P ∧ D ≠ 0 := by
  have hh : D.coeff n ≠ 0 := fun e => hn (by rw [← he,e,map_zero])
  have ht : At D n (D.coeff n) := ⟨hd,rfl⟩
  exact ⟨ht.order hh,by rw [ht.trail hh,he],ht.nonzero hh⟩

def curve (F : Series) : K[X] := F.map emb

theorem curve_inj : Function.Injective curve := Polynomial.map_injective _ emb_inj

theorem curve_sub (F G : Series) : curve (F-G) = curve F - curve G := Polynomial.map_sub ..

theorem curve_coeff (F : Series) (j : ℕ) : (curve F).coeff j = emb (F.coeff j) := coeff_map ..

theorem curve_order (F : Series) :
    (curve F).natTrailingDegree = F.natTrailingDegree := by
  by_cases h : F = 0
  · simp [h,curve]
  have hh : X^F.natTrailingDegree ∣ curve F := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [curve_coeff,coeff_eq_zero_of_lt_natTrailingDegree hi,map_zero]
  exact (Lead.order (F := curve F) (n := F.natTrailingDegree)
    ⟨hh,curve_coeff F _⟩ (emb_ne (trailingCoeff_ne_zero.mpr h)))


theorem cross_rows {S : Finset ℕ} (p : Pair a m s l h u v)
    (hd : ∀ x ∈ l, ∀ y ∈ h,
      entries S y-entries S x ≠ 0 ∧ 0 < (entries S y-entries S x).natTrailingDegree) :
    ∃ w, HighCol.Rows (entries S) l h w ∧ HighCol.Rows (entries S) h l w := by
  obtain ⟨x,hx⟩ := p.exists_left
  have hh : Common (l+h) (fun z => (entries S z).coeff 0) := by
    apply p.cross_common
    intro z hz y hy
    have he := coeff_eq_zero_of_lt_natTrailingDegree (hd z hz y hy).2
    rw [coeff_sub,sub_eq_zero] at he
    exact he.symm
  apply HighCol.rows_of_pair p (free_graded S)
    (b := (entries S x).coeff 0) (fun z hz y hy => sub_ne_zero.mp (hd z hz y hy).1)
    _ (fun z hz => hh z hz x (by simp [hx]))
  have he := root_constant S x
  rw [coeff_neg,show ∀ A, layer (-A) 0 = -layer A 0 by simp [layer],neg_inj] at he
  exact he.trans_ne one_ne_zero

theorem Face.positive {D : R[X]} {G : K[X]} {π : R →+* K[X]}
    (h : Face π D G) (hn : G ≠ 0) :
    D ≠ 0 ∧ 0 < D.natTrailingDegree :=
  ⟨trailingCoeff_ne_zero.mp (face_ne h hn),(h.other hn).1.trans_eq (h.other hn).2.1.symm⟩


end StanleyM3.Disjoint
