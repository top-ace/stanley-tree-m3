module
public import StanleyM3.Pairing.Supports

/-! A single parameter records the number of chosen high marks.
Factorial multiples of its coefficients are iterated derivatives. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e : ℕ} {D : Op} {c : ℕ → ℕ}
variable {f g f' g' : RTree → R}

def product (f : RTree → R) (l : Multiset RTree) := (l.map f).prod

def linProd (g f : RTree → R) (l : Multiset RTree) :=
  (l.map fun z => C (g z) + X*C (f z)).prod

def pencil (f : RTree → R) (l : Multiset RTree) := linProd Q f l

theorem lin_congr (hg : ∀ x ∈ l, g x = g' x) (hf : ∀ x ∈ l, f x = f' x) :
    linProd g f l = linProd g' f' l := by
  unfold linProd
  congr 1
  exact Multiset.map_congr rfl fun x hx => by rw [hf x hx,hg x hx]

theorem lin_cons (g f : RTree → R) (x : RTree) (l : Multiset RTree) :
    linProd g f (x ::ₘ l) = (C (g x)+X*C (f x)) * linProd g f l := by simp [linProd]

theorem lin_coeff (g f : RTree → R) (x : RTree) (l : Multiset RTree) (i : ℕ) :
    (linProd g f (x ::ₘ l)).coeff (i+1) =
      g x * (linProd g f l).coeff (i+1) + f x * (linProd g f l).coeff i := by
  rw [lin_cons,add_mul,coeff_add,coeff_C_mul,mul_assoc,coeff_X_mul,coeff_C_mul]

theorem lin_zero (g f : RTree → R) (l : Multiset RTree) :
    (linProd g f l).coeff 0 = product g l := by
  induction l using Multiset.induction_on with
  | empty => simp [linProd,product]
  | cons x l ih =>
    rw [lin_cons,add_mul,coeff_add,coeff_C_mul,mul_assoc,coeff_X_mul_zero,add_zero,ih]
    simp [product]

theorem lin_eval (g f : RTree → R) (l : Multiset RTree) (z : R) :
    (linProd g f l).eval z = product (fun x => g x+z*f x) l := by
  induction l using Multiset.induction_on with
  | empty => simp [linProd,product]
  | cons x l ih =>
    rw [lin_cons,eval_mul,eval_add,eval_mul,eval_X,eval_C,eval_C,ih]
    simp [product]

theorem lin_degree (g f : RTree → R) (l : Multiset RTree) :
    (linProd g f l).natDegree ≤ l.card := by
  induction l using Multiset.induction_on with
  | empty => simp [linProd]
  | cons x l ih =>
    rw [lin_cons,Multiset.card_cons,Nat.add_comm]
    exact natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_add_le_of_degree_le (by simp)
        (natDegree_mul_le.trans (by simp))) ih)

theorem lin_top (g f : RTree → R) (l : Multiset RTree) :
    (linProd g f l).coeff l.card = product f l := by
  induction l using Multiset.induction_on with
  | empty => simp [linProd,product]
  | cons x l ih =>
    rw [Multiset.card_cons,lin_coeff,coeff_eq_zero_of_natDegree_lt
      (Nat.lt_succ_of_le (lin_degree g f l)),ih,mul_zero,zero_add]
    simp [product]

theorem Direction.iter_affine (hd : Direction a L c D) (hb : Low L B)
    (he : D F = B) (G : R) (j : ℕ) :
    (D^j) (F*G) = F*(D^j) G + j • (B*(D^(j-1)) G) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,map_add,map_nsmul,hd.leibniz,hd.leibniz,
      he,hd.kill hb,zero_mul,zero_add,Nat.add_sub_cancel,mul_apply_eq_comp]
    cases j with
    | zero => simp [add_comm]
    | succ j =>
      rw [Nat.add_sub_cancel,← mul_apply_eq_comp D (D^j),← pow_succ']
      simp only [nsmul_eq_mul,Nat.cast_succ]
      ring

theorem Direction.iter_one (hd : Direction a L c D) (i : ℕ) : (D^(i+1)) 1 = 0 := by
  rw [pow_succ,mul_apply_eq_comp,hd.kill (low_degree (by simp)),map_zero]

theorem pencil_coeff (hd : Direction a L c D) (ha : ∀ z ∈ l, z.order = a)
    (hf : ∀ z ∈ l, D z.Q = f z) (i : ℕ) :
    (D^i) (forest l) = i.factorial • (pencil f l).coeff i := by
  induction l using Multiset.induction_on generalizing i with
  | empty =>
    cases i with
    | zero => simp [pencil,linProd]
    | succ i =>
      rw [forest_zero,hd.iter_one,pencil,linProd,Multiset.map_zero,Multiset.prod_zero,coeff_one]
      simp
  | @cons x l ih =>
    have hm := Multiset.mem_cons_self x l
    have hb := hd.affine ((bounds x).1.trans_eq (ha x hm))
    rw [hf x hm] at hb
    have hl := ih (fun z hz => ha z (Multiset.mem_cons_of_mem hz))
      (fun z hz => hf z (Multiset.mem_cons_of_mem hz))
    cases i with
    | zero => rw [pencil,lin_zero]; simp [product,forest]
    | succ i =>
      rw [forest_cons,hd.iter_affine hb (hf x hm),Nat.add_sub_cancel,hl,hl]
      unfold pencil
      rw [lin_coeff,Nat.factorial_succ]
      simp only [nsmul_eq_mul,Nat.cast_mul]
      ring

end StanleyM3.Pairing

