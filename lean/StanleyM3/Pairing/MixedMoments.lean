module
public import StanleyM3.Pairing.Deck

/-! Polarizing the truncated Newton identities yields all mixed marked
power sums. The leading homogeneous label may be pulled out before
reading the remaining weight. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {e : ℕ} {f g : RTree → R} {ε : ℚ}

def momentPoly (f g : RTree → R) (n : ℕ) (l : Multiset RTree) :=
  (l.map fun x => (C (f x)*X+C (g x))^n).sum

theorem moment_eval (f g : RTree → R) (n : ℕ) (l : Multiset RTree) (z : R) :
    (momentPoly f g n l).eval z = (l.map fun x => (z*f x+g x)^n).sum := by
  induction l using Multiset.induction_on with
  | empty => simp [momentPoly]
  | cons x l ih =>
    unfold momentPoly at *
    rw [Multiset.map_cons,Multiset.sum_cons,eval_add,ih,eval_pow,eval_add,eval_mul,eval_C,
      eval_X,eval_C,mul_comm,Multiset.map_cons,Multiset.sum_cons]

theorem affine_power (A B : R) (i j : ℕ) :
    ((C A*X+C B)^(i+j)).coeff i = (i+j).choose i • (A^i*B^j) := by
  have he (d : ℕ) :
      (C A*X)^d * C B^(i+j-d) * ((i+j).choose d : R[X]) =
      C (A^d*B^(i+j-d)*((i+j).choose d : R)) * X^d := by
    rw [map_mul,map_mul,map_pow,map_pow,map_natCast,mul_pow]
    ring
  rw [add_pow,finsetSum_coeff]
  simp_rw [he,coeff_C_mul_X_pow]
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega)),ite_eq_left rfl,
    Nat.add_sub_cancel_left,nsmul_eq_mul,mul_comm]
  exact fun d _ hd => ite_eq_right hd.symm

theorem moment_coeff (f g : RTree → R) (l : Multiset RTree) (i j : ℕ) :
    (momentPoly f g (i+j) l).coeff i =
      (i+j).choose i • (l.map fun x => f x^i * g x^j).sum := by
  induction l using Multiset.induction_on with
  | empty => simp [momentPoly]
  | cons x l ih =>
    unfold momentPoly at *
    rw [Multiset.map_cons,Multiset.sum_cons,coeff_add,affine_power,ih,Multiset.map_cons,
      Multiset.sum_cons,smul_add]

theorem Stage.moments (w : Stage a m s k L e l h u)
    (hf : Supports a L e (l+h) f) (hg : Supports a L e (l+h) g) (i j : ℕ) :
    Agree (m*k) (l.map fun x => f x^i * g x^j).sum (h.map fun x => f x^i * g x^j).sum := by
  have hh := agree_coeff (n := m*k) (P := momentPoly f g (i+j) l)
    (Q := momentPoly f g (i+j) h) (fun z => by
      rw [moment_eval,moment_eval]
      exact w.powers ((hf.scale (low_const _ z)).plus hg) _) i
  rw [moment_coeff,moment_coeff] at hh
  exact Agree.cancel_smul (Nat.choose_pos (Nat.le_add_right _ _)).ne' hh

theorem sum_layer (l : Multiset RTree) (f : RTree → R) (n : ℕ) :
    layer (l.map f).sum n = (l.map fun x => layer (f x) n).sum := by
  induction l using Multiset.induction_on with
  | empty => simp [layer]
  | cons x l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Connected.layer_add,ih,Multiset.map_cons,
      Multiset.sum_cons]

namespace Deck
variable (D : Deck m l h)

theorem contrast_level (f : RTree → R) (i : ℕ) :
    contrast Fr m (D.level f i) = emb (layer (bracket l h f) i) := by
  rw [level,contrast_col,bracket,bracket,StanleyM3.Path.layer_sub,sum_layer,sum_layer]

theorem zero_level (he : Agree n (l.map f).sum (h.map f).sum) (hi : i < n) :
    contrast Fr m (D.level f i) = 0 := by
  rw [contrast_level,bracket,layers_agree (agree_sub.mpr he) hi,map_zero]

theorem level_pure (hp : ∀ z ∈ l+h, Pure n (f z)) (g : RTree → R) (i : ℕ) :
    D.level (fun z => f z*g z) (n+i) = D.col f * D.level g i := by
  funext j
  rw [level,level,Pi.mul_apply,col_apply,col_apply,col_apply,
    mul_comm (f _),M3.split_pure (hp _ (D.mem j)),ite_eq_left (Nat.le_add_right ..),
    Nat.add_sub_cancel_left,map_mul,mul_comm]

theorem level_top (hp : ∀ z ∈ l+h, WeightAt (f z) n (g z)) :
    D.level f n = D.col g := D.col_congr fun z hz => (hp z hz).value

theorem level_low (hp : ∀ z ∈ l+h, Agree n (f z) 0) (hi : i < n) :
    D.level f i = 0 := by
  funext j
  rw [level,col_apply,layers_agree (hp _ (D.mem j)) hi,map_zero]
  rfl

end Deck

theorem weight_power (hf : WeightAt F n A) (j : ℕ) : WeightAt (F^j) (j*n) (A^j) := by
  induction j with
  | zero => simp only [pow_zero,zero_mul]; exact ⟨fun _ h => by omega,by simp [layer]⟩
  | succ j ih => rw [pow_succ,pow_succ,Nat.succ_mul]; exact ih.mul hf

namespace Probe
variable (p : Probe a m s k L e l h u ε f g)
include p

theorem power_level (D : Deck m l h) (i j : ℕ) (hn : i*k+n < m*k) :
    contrast Fr m (D.col (label k)^i * D.level (fun z => f z^j) n) = 0 := by
  have he := D.zero_level (p.moments (p.toStage.theta (.inl p.later)) p.support i j) hn
  have hh (z : RTree) (_ : z ∈ l+h) : Pure (i*k) (label k z ^ i) := by
    rw [Nat.mul_comm]
    exact pure_pow (layer_pure _ _) _
  rw [D.level_pure (f := fun z => label k z ^ i) (g := fun z => f z ^ j) hh,
    show D.col (fun z => label k z ^ i) = D.col (label k)^i from map_pow D.col _ _] at he
  exact he

theorem vanishing (D : Deck m l h) :
    Vanish (D.col (label k)) (D.col g) (m-1) := by
  intro i j hij
  have hm := p.three
  have he := p.power_level D i j (n := j*k)
    (by rw [← Nat.add_mul];exact Nat.mul_lt_mul_of_pos_right (by omega) p.positive)
  rw [D.level_top (f := fun z => f z^j) (g := fun z => g z^j)
      (fun z hz => weight_power (p.lead z hz) j),
    show D.col (fun z => g z ^ j) = D.col g^j from map_pow D.col _ _] at he
  exact he

end Probe
end StanleyM3.Pairing

