module
public import StanleyM3.Shared.Sizes

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open StanleyM3.Path
variable {K : Type} [Field K] [CharZero K] (φ : Z →+* K)

def extend : R →+* K := MvPolynomial.eval₂Hom (algebraMap ℚ K)
  (fun i => φ (MvPolynomial.X i))

theorem extend_embed : (extend φ).comp embed = φ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply,embed,MvPolynomial.map_C,extend,MvPolynomial.eval₂Hom_C]
    simp
  intro i
  simp [extend,embed]

theorem extend_P (x : RTree) : extend φ x.P = φ (Pz x) := by
  rw [← embed_P,← RingHom.comp_apply,extend_embed]

theorem extend_Q (x : RTree) : (wt x.Q).map (extend φ) = atom φ x := by
  rw [← atom_embed,natural_atom,extend_embed]

variable {S : Type} [CommRing S] (ψ : R →+* S)

def readout : R →+* S[X] := (mapRingHom ψ).comp wt.toRingHom

theorem read_entry (F : R) (i : ℕ) : (readout ψ F).coeff i = ψ (layer F i) :=
  coeff_map ..

theorem read_one (F : R) : (readout ψ F).eval 1 = ψ F := by
  change ((wt F).map ψ).eval 1 = _
  conv_lhs => rw [← map_one ψ,eval_map_apply,wt_one]

theorem read_complete (he : readout ψ F = readout ψ G) (n : ℕ) :
    readout ψ (complete n F) = readout ψ (complete n G) := by
  have hh : ψ (complete n F) = ψ (complete n G) := by
    simp only [complete,map_sum,map_mul,← read_entry,he]
  change (wt _).map ψ = (wt _).map ψ
  rw [complete_pure,complete_pure,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_mul,Polynomial.map_C,hh]

theorem read_rebuild (he : readout ψ F = readout ψ G) (p : List RTree) (n : ℕ) :
    readout ψ (rebuild p n F) = readout ψ (rebuild p n G) := by
  induction p with
  | nil => exact he
  | cons w p ih =>
    rw [rebuild,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,raiseMap]
    simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_mul,map_add,read_complete ψ ih,ih]

theorem read_sum (hl : ∀ x ∈ l, x.order = a) (hh : ∀ x ∈ h, x.order = a)
    (he : readout ψ (l.map P).sum = readout ψ (h.map P).sum) :
    readout ψ (l.map Q).sum = readout ψ (h.map Q).sum := by
  simp only [show (Q : RTree → R) = fun x => x.P+x.U from funext Q_eq,Multiset.sum_map_add,
    Connected.sum_U hl,Connected.sum_U hh,map_add,read_complete ψ he,he]

theorem read_plug {t : Multiset RTree} (p : List RTree) (ht : ∀ x ∈ t, x.order = a) :
    ((t.map (plug p)).map P).sum = rebuild p a (t.map P).sum := by
  rw [map_multiset_sum,Multiset.map_map,Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun x hx => ?_)
  simp only [Function.comp_def,← ht _ hx,rebuild_P]

omit [CommRing S] in
theorem sum_path_prefix (p : List RTree) (hl : ∀ x ∈ l, x.order = a) :
    Agree a (((l.map (plug p)).map Q).sum) (off p * (l.map P).sum) := by
  induction l using Multiset.induction_on with
  | empty => simp [Agree.refl]
  | cons x l ih =>
    have hx := hl x (by simp)
    have hh := (truncate_Q (plug p x)).mono (show a ≤ (plug p x).order by rw [order_plug];omega)
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,
      Multiset.sum_cons,mul_add]
    exact (hh.trans ((truncate_path p x).mono hx.ge)).add <|
      ih fun y hy => hl y (by simp [hy])


theorem atom_sum (t : Multiset RTree) :
    (t.map (atom φ)).sum = readout (extend φ) (t.map Q).sum := by
  rw [map_multiset_sum,Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun x _ => (extend_Q φ x).symm)

theorem down_sum (p : List RTree) (hp : 0 < a) (hl : ∀ x ∈ l, x.order = a)
    (hh : ∀ x ∈ h, x.order = a)
    (he : X^a ∣ ((l.map (plug p)).map (atom φ)).sum-((h.map (plug p)).map (atom φ)).sum) :
    readout (extend φ) (l.map P).sum = readout (extend φ) (h.map P).sum := by
  let ψ := extend φ
  let D := (l.map P).sum - (h.map P).sum
  have he' : X^a ∣ readout ψ (off p*D) := by
    have hw := (sum_path_prefix p hl).sub (sum_path_prefix p hh)
    rw [← mul_sub] at hw
    rw [atom_sum,atom_sum,← map_sub] at he
    apply X_pow_dvd_iff.mpr
    intro i hi
    have e := X_pow_dvd_iff.mp he i hi
    rw [read_entry,hw i hi] at e
    rw [read_entry]
    exact e
  rw [map_mul,mul_comm] at he'
  have hc := cancel_mod (show (readout ψ (off p)).coeff 0 ≠ 0 by
    rw [read_entry,off_zero,map_one];exact one_ne_zero) he'
  rw [← sub_eq_zero,← map_sub]
  change readout ψ D = 0
  ext i : 2
  rw [coeff_zero]
  by_cases hi : i < a
  · exact X_pow_dvd_iff.mp hc i hi
  have hs : (wt D).natDegree < a := by
    rw [show D = _ from rfl,map_sub]
    exact (natDegree_sub_le ..).trans_lt (max_lt (sum_P_degree hl hp) (sum_P_degree hh hp))
  rw [read_entry,layer,coeff_eq_zero_of_natDegree_lt (hs.trans_le (le_of_not_gt hi)),map_zero]

end StanleyM3.Shared
