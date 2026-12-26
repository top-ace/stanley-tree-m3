module
public import StanleyM3.Shared.Transfer

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

variable {S : Type} [CommRing S] {A' : RTree → S[X]} {f : RTree → S}

theorem board_cons (A f : RTree → S) (x : RTree) (l : Multiset RTree) (j r : ℕ) :
    ((board A f (x ::ₘ l)).coeff j).coeff r =
      A x * ((board A f l).coeff j).coeff r +
      (if 1 ≤ r then ((board A f l).coeff j).coeff (r-1) else 0) +
      (if 1 ≤ j then f x * ((board A f l).coeff (j-1)).coeff r else 0) := by
  rw [board,lin_cons,add_mul,coeff_add,coeff_C_mul,add_mul,mul_assoc,coeff_add,coeff_add,
    coeff_C_mul]
  cases j <;> cases r <;> simp [coeff_X_mul,board]

theorem board_high (ha : ∀ x ∈ l, (A' x).natDegree ≤ a)
    (hi : l.card*a < i+(j+r)*a) :
    (((board A' (C ∘ f) l).coeff j).coeff r).coeff i = 0 := by
  induction l using Multiset.induction_on generalizing i j r with
  | empty =>
    cases j <;> cases r <;> cases i <;> simp_all [board,lin,coeff_one]
  | cons x l ih =>
    rw [Multiset.card_cons,Nat.succ_mul] at hi
    have h₁ {i j r : ℕ} := ih (i:=i) (j:=j) (r:=r) (fun y hy => ha y (by simp [hy]))
    rw [board_cons,coeff_add,coeff_add]
    have hz : (A' x*((board A' (C ∘ f) l).coeff j).coeff r).coeff i = 0 := by
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨d,e⟩ he
      have h := Finset.mem_antidiagonal.mp he
      change d+e=i at h
      by_cases h' : a < d
      · rw [coeff_eq_zero_of_natDegree_lt ((ha x (by simp)).trans_lt h'),zero_mul]
      rw [h₁ (i:=e) (j:=j) (r:=r) (by omega),mul_zero]
    rw [hz,zero_add]
    have h₂ : (if 1 ≤ r then ((board A' (C ∘ f) l).coeff j).coeff (r-1) else 0).coeff i = 0 := by
      split
      · next h =>
          apply h₁
          rw [show j+r=j+(r-1)+1 by omega,Nat.succ_mul] at hi
          omega
      exact coeff_zero _
    rw [h₂,zero_add]
    split
    · next h =>
        rw [Function.comp_apply,coeff_C_mul]
        rw [show j+r=j-1+r+1 by omega,Nat.succ_mul] at hi
        rw [h₁ (i:=i) (j:=j-1) (r:=r) (by omega),mul_zero]
    exact coeff_zero _

theorem atom_degree (φ : Z →+* S) (x : RTree) : (atom φ x).natDegree ≤ x.order :=
  Polynomial.natDegree_map_le.trans (degree_Qz x)

theorem grid_high (φ : Z →+* S) (g : Data a m s k l h u) (hi : m*a < i+(j+r)*a) :
    (((grid φ g.beta l h).coeff i).coeff j).coeff r = 0 := by
  rw [grid_entry,coeff_sub,coeff_sub,coeff_sub,
    board_high (fun y hy => (atom_degree φ y).trans_eq (g.left y hy)) (by rwa [g.lenL]),
    board_high (fun y hy => (atom_degree φ y).trans_eq (g.right y hy)) (by rwa [g.lenR]),
    sub_self]

end StanleyM3.Shared
