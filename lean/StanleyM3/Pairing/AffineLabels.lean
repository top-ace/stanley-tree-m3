module
public import StanleyM3.Pairing.MixedMoments

/-! A column affine in the leading labels has a single common secant
slope. Its marked coefficients are the binomial expansion of this slope. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e t : ℕ} {f g : RTree → R} {ε : ℚ} {c d' : Fr}

theorem affine_coeff (c : Fr) (hq : q ≤ m) :
    ((1+X*C c)^m).coeff q = c^q * (m.choose q : Fr) := by
  rw [add_comm,add_pow,finsetSum_coeff]
  have ht (i : ℕ) : (X*C c)^i * 1^(m-i) * (m.choose i:Fr[X]) =
      C (c^i * (m.choose i:Fr)) * X^i := by
    rw [map_mul,map_pow,map_natCast,mul_pow];ring
  simp_rw [ht,coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single_of_mem q (Finset.mem_range.mpr (Nat.lt_succ_of_le hq)),
    ite_eq_left rfl]
  exact fun i _ hi => ite_eq_right (Ne.symm hi)

theorem affine_lin (he : ∀ z ∈ h, emb (g z) = c * emb (f z)) :
    (linProd f g h).map emb = C (emb (product f h)) * (1+X*C c)^h.card := by
  induction h using Multiset.induction_on with
  | empty => simp [linProd,product]
  | @cons y h ih =>
    rw [lin_cons,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_X,Polynomial.map_C,Polynomial.map_C,
      he y (Multiset.mem_cons_self ..),ih (fun z hz => he z (Multiset.mem_cons_of_mem hz)),
      show product f (y ::ₘ h) = f y * product f h by simp [product],map_mul,map_mul,map_mul,
      Multiset.card_cons,pow_succ]
    ring

theorem Deck.affine_values (D : Deck m l h)
    (he : c • D.col (label k) + d' • (1:Vec Fr m) = D.col g)
    (hx : x ∈ l+h) : emb (g x) = c * emb (label k x) + d' := by
  obtain ⟨i,rfl⟩ := D.occurs hx
  have he' := congrFun he i
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,smul_eq_mul,
    mul_one,col_apply,col_apply] at he'
  exact he'.symm

namespace Probe
variable (p : Probe a m s k L e l h u ε f g)
include p

theorem affine_delta (D : Deck m l h)
    (he : c • D.col (label k) + d' • (1:Vec Fr m) = D.col g) (hq : q ≤ m) :
    emb (deltaAt k l h g q) = emb (labelDelta k l h) * (c^q * (m.choose q:Fr)) := by
  obtain ⟨x,hx⟩ := p.exists_left
  have hz : labelDelta k l h = -(product (relative (label k) x) h) := by
    have hh := p.relative_delta hx 0
    rwa [deltaAt,coeff_sub,lin_zero,lin_zero,lin_zero] at hh
  have ht (y) (hy : y ∈ h) : emb (relative g x y) = c * emb (relative (label k) x y) := by
    rw [relative,relative,map_sub,map_sub,
      D.affine_values he (Multiset.mem_add.mpr (.inr hy)),
      D.affine_values he (Multiset.mem_add.mpr (.inl hx))]
    ring
  rw [p.relative_delta hx,map_neg,← coeff_map,affine_lin ht,p.lenR,coeff_C_mul,
    affine_coeff _ hq,hz,map_neg,neg_mul]

theorem affine_constant (D : Deck m l h) (hu : Unmatched a m s k l h u)
    (he : D.col g ∈ affineLine (D.col (label k))) (hz : deltaAt k l h g 1 = 0) :
    Common (l+h) g := by
  obtain ⟨c,d',hh⟩ := line_mem.mp he
  have hm := p.three
  have heq := p.affine_delta D hh (q := 1) (by omega)
  rw [hz,map_zero,pow_one,show m.choose 1 = m by simp] at heq
  have hc := (mul_eq_zero.mp ((mul_eq_zero.mp heq.symm).resolve_left (emb_ne hu.nonzero))).resolve_right
    (Nat.cast_ne_zero.mpr (by omega))
  rw [hc,zero_smul,zero_add] at hh
  exact D.common_of_col hh.symm

theorem affine_relation (D : Deck m l h) (hm : m = 3)
    (he : D.col g ∈ affineLine (D.col (label k))) :
    (deltaAt k l h g 1)^2 = 3*labelDelta k l h*deltaAt k l h g 2 := by
  obtain ⟨c,d',hh⟩ := line_mem.mp he
  apply emb_injective
  rw [map_pow,map_mul,map_mul,map_ofNat,p.affine_delta D hh (q := 1) (by omega),
    p.affine_delta D hh (q := 2) (by omega),hm]
  norm_num [Nat.choose]
  ring

end Probe

theorem Here.nonlinear (w : Here a m s k j b t l h u) (D : Deck m l h) :
    D.col (scaled (k-t) (upperLayer j t)) ∉ affineLine (D.col (label k)) :=
  fun he => w.varies (w.probe.affine_constant D w.toUnmatched he
    (w.delta_zero (by decide) (by have := w.three;omega)))

end StanleyM3.Pairing

