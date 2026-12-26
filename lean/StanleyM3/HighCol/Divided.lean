module
public import StanleyM3.HighCol.Initial

/-! The polynomial divided difference extends to coincident arguments.
For two distinct occurrences in one row list it annihilates the whole
product, including when the corresponding rooted trees are isomorphic. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial

section Ring
variable {B : Type} [CommRing B] [IsDomain B]

def diff (P : B[X]) (x y : B) : B := (P /ₘ (X-C y)).eval x

omit [IsDomain B] in
theorem diff_eq (P : B[X]) (y : B) :
    (X-C y) * (P /ₘ (X-C y)) = P - C (P.eval y) := by
  have h := modByMonic_add_div P (X-C y)
  rw [modByMonic_X_sub_C_eq_C_eval, add_comm] at h
  exact eq_sub_of_add_eq h

theorem diff_spec (P Q : B[X]) (x y : B)
    (h : (X-C y)*Q = P - C (P.eval y)) : diff P x y = Q.eval x := by
  have he := mul_left_cancel₀ (X_sub_C_ne_zero y) ((diff_eq P y).trans h.symm)
  rw [diff, he]

theorem diff_sub (P Q : B[X]) (x y : B) :
    diff (P-Q) x y = diff P x y - diff Q x y := by
  change diff (P-Q) x y = (P /ₘ (X-C y)).eval x - (Q /ₘ (X-C y)).eval x
  rw [← eval_sub]
  apply diff_spec
  rw [mul_sub, diff_eq P y, diff_eq Q y, eval_sub, map_sub]
  ring

theorem diff_mul (P Q : B[X]) (x y : B) :
    diff (P*Q) x y = P.eval x * diff Q x y + diff P x y * Q.eval y := by
  have h : diff (P*Q) x y =
      (P * (Q /ₘ (X-C y)) + (P /ₘ (X-C y))*C (Q.eval y)).eval x := by
    apply diff_spec
    rw [mul_add, mul_left_comm _ P, diff_eq Q y, ← mul_assoc _ _ (C (Q.eval y)),
      diff_eq P y, eval_mul, map_mul]
    ring
  rw [h, eval_add, eval_mul, eval_mul, eval_C]
  rfl

@[simp] theorem diff_C (a x y : B) : diff (C a) x y = 0 := by
  simpa using (diff_spec (C a) 0 x y (by simp))

@[simp] theorem diff_one (x y : B) : diff 1 x y = 0 := by
  simpa only [map_one] using diff_C 1 x y

@[simp] theorem diff_affine (a x y : B) : diff (X+C a) x y = 1 := by
  have h := diff_spec (X+C a) 1 x y (by rw [eval_add, eval_X, eval_C, map_add]; ring)
  exact h.trans eval_one

end Ring

variable {α : Type} {f : α → R[X]} {s l t : Multiset α} {x y z : α}

/-- A multiset of monic linear factors in the free variable. -/
def factors (f : α → R[X]) (s : Multiset α) : R[X][X] := (s.map fun x => X+C (f x)).prod

def cross (f : α → R[X]) (s : Multiset α) (x : α) := (s.map fun y => f y - f x).prod

def tangent (f : α → R[X]) (s : Multiset α) (x z : α) :=
  diff (factors f s) (-f x) (-f z)

theorem factors_add (f : α → R[X]) (s t : Multiset α) :
    factors f (s+t) = factors f s * factors f t := by simp [factors]

theorem factors_cons (f : α → R[X]) (s : Multiset α) (x : α) :
    factors f (x ::ₘ s) = (X+C (f x))*factors f s := by simp [factors]

theorem cross_add (f : α → R[X]) (s t : Multiset α) (x : α) :
    cross f (s+t) x = cross f s x * cross f t x := by simp [cross]

theorem cross_cons (f : α → R[X]) (s : Multiset α) (x y : α) :
    cross f (y ::ₘ s) x = (f y - f x)*cross f s x := by simp [cross]

theorem factors_eval (f : α → R[X]) (s : Multiset α) (x : α) :
    (factors f s).eval (-f x) = cross f s x := by
  induction s using Multiset.induction_on with
  | empty => simp [factors, cross]
  | cons y s ih =>
    rw [factors_cons, eval_mul, eval_add, eval_X, eval_C, ih, cross_cons, sub_eq_add_neg, add_comm]

theorem tangent_add (f : α → R[X]) (s t : Multiset α) (x z : α) :
    tangent f (s+t) x z =
      cross f s x * tangent f t x z + tangent f s x z * cross f t z := by
  rw [tangent, factors_add, diff_mul, factors_eval, factors_eval]
  rfl

theorem tangent_cons (f : α → R[X]) (s : Multiset α) (x z y : α) :
    tangent f (y ::ₘ s) x z = (f y - f x) * tangent f s x z + cross f s z := by
  rw [tangent, factors_cons, diff_mul, eval_add, eval_X, eval_C, diff_affine,
    one_mul, factors_eval, sub_eq_add_neg, add_comm (-f x)]
  rfl

theorem tangent_zero (f : α → R[X]) (s : Multiset α) (x z : α) :
    tangent f (x ::ₘ z ::ₘ s) x z = 0 := by
  rw [tangent_cons, cross_cons, sub_self, sub_self, zero_mul, zero_mul, zero_add]

theorem cross_zero (f : α → R[X]) (hx : x ∈ s) : cross f s x = 0 := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [cross_cons, sub_self, zero_mul]

end StanleyM3.HighCol
