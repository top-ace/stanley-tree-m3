module
public import StanleyM3.HFT.ModEight
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.FieldTheory.Separable
@[expose] public section
noncomputable section
namespace StanleyM3.HFT.Galois
open Polynomial
variable (K : Type) {L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} [NeZero m] {ζ a : L}

def fixPower (a : L) (m : ℕ) : Subgroup (L ≃ₐ[K] L) where
  carrier := {σ | σ (a^m) = a^m}
  one_mem' := rfl
  mul_mem' {σ τ} hs ht := by
    change σ (τ (a^m)) = a^m
    rw [show τ (a^m) = _ from ht]; exact hs
  inv_mem' {σ} hs := by
    change σ.symm (a^m) = a^m
    exact σ.symm_apply_eq.mpr (Eq.symm hs)

def val (a ζ : L) (i : ZMod m) := a * ζ ^ i.val

theorem val_inj (hζ : IsPrimitiveRoot ζ m) (ha : a ≠ 0) :
    Function.Injective (val (m := m) a ζ) := by
  intro i j h
  exact ZMod.val_injective m (hζ.pow_inj i.val_lt j.val_lt (mul_left_cancel₀ ha h))

omit [NeZero m] in
theorem val_pow (hζ : IsPrimitiveRoot ζ m) (i : ZMod m) :
    val a ζ i ^ m = a^m := by
  rw [val,mul_pow,← pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow,mul_one]

theorem shift_exists (hζ : IsPrimitiveRoot ζ m) (ha : a ≠ 0)
    (g : fixPower K a m) : ∃ i : ZMod m, val a ζ i = g.val a := by
  have he : (g.val a / a)^m = 1 := by
    rw [div_pow,← map_pow,show g.val (a^m) = a^m from g.property,div_self (pow_ne_zero _ ha)]
  obtain ⟨i,hi,h⟩ := hζ.eq_pow_of_pow_eq_one he
  exact ⟨i,by rw [val,ZMod.val_natCast_of_lt hi,h,mul_div_cancel₀ _ ha]⟩

def shift (hζ : IsPrimitiveRoot ζ m) (ha : a ≠ 0)
    (g : fixPower K a m) := (shift_exists K hζ ha g).choose

theorem transform (hζ : IsPrimitiveRoot ζ m) (ha : a ≠ 0) (g : fixPower K a m)
    (i : ZMod m) :
    val a ζ ((hζ.autToPow K g.val : ZMod m)*i + shift K hζ ha g) = g.val (val a ζ i) := by
  have hm : ∀ n, ζ ^ (n % m) = ζ ^ n := by
    intro n
    exact (congrArg (fun d => ζ ^ (n%d)) hζ.eq_orderOf).trans (pow_mod_orderOf _ _)
  have hs : a * ζ ^ (shift K hζ ha g).val = g.val a := (shift_exists K hζ ha g).choose_spec
  rw [val,ZMod.val_add,hm,pow_add,ZMod.val_mul,hm,pow_mul,hζ.autToPow_spec K g.val,
    mul_comm _ (ζ^_),← mul_assoc,hs,val,map_mul,map_pow]

def action (hζ : IsPrimitiveRoot ζ m) (ha : a ≠ 0) : Affine (fixPower K a m) m where
  a := (hζ.autToPow K).comp (fixPower K a m).subtype
  b := shift K hζ ha
  mul g h := by
    apply val_inj hζ ha
    have e (s : fixPower K a m) : val a ζ (shift K hζ ha s) = s.val a :=
      (shift_exists K hζ ha s).choose_spec
    rw [e]
    exact ((transform K hζ ha g _).trans (congrArg g.val (e h))).symm

variable [CharZero K] [IsAlgClosure K L]

def images (a : L) := Set.range (fun σ : L ≃ₐ[K] L => σ a)

theorem images_eq (a : L) : images K a = (minpoly K a).rootSet L := by
  ext b
  rw [mem_rootSet]
  constructor
  · rintro ⟨σ,rfl⟩
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),?_⟩
    rw [← minpoly.algEquiv_eq σ a,minpoly.aeval]
  · exact fun h => minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic _) h.2

instance images_finite (a : L) : Finite (images K a) := by rw [images_eq]; infer_instance

theorem images_card (a : L) : Nat.card (images K a) = (minpoly K a).natDegree := by
  rw [images_eq,Nat.card_eq_fintype_card]
  let _ : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  exact card_rootSet_eq_natDegree (minpoly.irreducible
    (Algebra.IsIntegral.isIntegral _)).separable (IsAlgClosed.splits _)


def rep (a : L) (x : images K a) : L ≃ₐ[K] L := x.property.choose
omit [CharZero K] [IsAlgClosure K L] in
theorem rep_val (a : L) (x : images K a) : rep K a x a = x.val := x.property.choose_spec

theorem multiplier_bound (hζ : IsPrimitiveRoot ζ m) (ha : a ≠ 0) :
    Nat.card (images K ζ) ≤ Nat.card (images K (a^m)) * Nat.card (action K hζ ha).a.range := by
  let A := action K hζ ha
  let w : A.a.range → fixPower K a m := fun y => y.property.choose
  let F : images K (a^m) × A.a.range → images K ζ := fun t =>
    ⟨_,rep K _ t.1 * (w t.2).val,rfl⟩
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_surjective F
  rintro ⟨_,σ,rfl⟩
  let x : images K (a^m) := ⟨_,σ,rfl⟩
  let τ := rep K _ x
  have he : τ (a^m) = σ (a^m) := rep_val K _ x
  let g : fixPower K a m := ⟨τ.symm * σ,by
    change τ.symm (σ (a^m)) = a^m
    rw [← he,τ.symm_apply_apply]⟩
  let y := A.a.rangeRestrict g
  have hw : hζ.autToPow K (w y).val = hζ.autToPow K g.val := y.property.choose_spec
  refine ⟨(x,y),Subtype.ext ?_⟩
  change τ ((w y).val ζ) = σ ζ
  rw [← hζ.autToPow_spec K,hw,hζ.autToPow_spec K]
  exact τ.apply_symm_apply _

theorem orbit_bound (hζ : IsPrimitiveRoot ζ m) (ha : a ≠ 0) (i : ZMod m) :
    Nat.card (images K (a^m)) * Nat.card ((action K hζ ha).orbit i) ≤
      Nat.card (images K (val a ζ i)) := by
  let A := action K hζ ha
  let F : images K (a^m) × A.orbit i → images K (val a ζ i) := fun t =>
    ⟨rep K _ t.1 (val a ζ t.2.val),by
      obtain ⟨g,hg⟩ := t.2.property
      refine ⟨rep K _ t.1 * g.val,?_⟩
      change rep K _ t.1 (g.val (val a ζ i)) = _
      rw [← hg]
      exact congrArg (rep K _ t.1) (transform K hζ ha g i).symm⟩
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective F
  rintro ⟨x,s⟩ ⟨y,t⟩ he
  have h : rep K _ x (val a ζ s.val) = rep K _ y (val a ζ t.val) :=
    congrArg (fun z : images K (val a ζ i) => z.val) he
  have hp := congrArg (fun z => z ^ m) h
  rw [← map_pow,← map_pow,val_pow hζ,val_pow hζ,rep_val,rep_val] at hp
  have : x = y := Subtype.ext hp
  subst y
  exact Prod.ext rfl (Subtype.ext (val_inj hζ ha ((rep K _ x).injective h)))

/-- Field-theoretic form of the affine lemma for any characteristic-zero
base over which the cyclotomic polynomial is irreducible. -/
theorem degree_orbit (hζ : IsPrimitiveRoot ζ m) (ha : a ≠ 0)
    (hc : Irreducible (cyclotomic m K)) :
    ∃ i : ZMod m, m.totient ≤ Affine.loss m * (minpoly K (a * ζ^i.val)).natDegree := by
  obtain ⟨i,h⟩ := Affine.orbits (NeZero.pos m) (action K hζ ha)
  refine ⟨i,?_⟩
  have hz := multiplier_bound K hζ ha
  rw [images_card,← hζ.minpoly_eq_cyclotomic_of_irreducible hc,natDegree_cyclotomic] at hz
  have hi := orbit_bound K hζ ha i
  rw [images_card K (val a ζ i)] at hi
  exact hz.trans ((Nat.mul_le_mul_left _ h).trans (by
    rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hi))

end StanleyM3.HFT.Galois
