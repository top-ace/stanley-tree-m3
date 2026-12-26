module
public import StanleyM3.Cross.JetTop

/-! Highest derivatives of an indexed affine product. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

open Module.End
open Pairing (Op)
variable {D E : Op} {S : Finset (Fin m)} {f : Fin m → RTree} {L V : Fin m → R}

theorem Action.constant (hd : Action a r D) (he : D A=0) (F : R) (j : ℕ) :
    (D^j) (A*F) = A*((D^j) F) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,hd.leibniz,he,zero_mul,zero_add,mul_apply_eq_comp]

theorem Action.exhaust (hd : Action a r D) (hd₁ : ∀ i, D (f i).Q=L i)
    (hd₂ : ∀ i,D (L i)=0) (he : S.card=n) :
    (D^n) (∏ i ∈ S,(f i).Q)=n.factorial*∏ i ∈ S,L i := by
  induction n generalizing S with
  | zero =>
    rw [card_eq_zero.mp he]
    simp
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp,hd.prod,map_sum]
    calc
      _ = ∑ _i ∈ S,(n.factorial:R)*∏ j ∈ S,L j := by
        refine sum_congr rfl fun i hi => ?_
        rw [hd₁ i,hd.constant (hd₂ i),ih (by rw [card_erase_of_mem hi,he,Nat.add_sub_cancel]),
          ← prod_erase_mul _ _ hi]
        ring
      _ = _ := by rw [sum_const,he,nsmul_eq_mul,Nat.factorial_succ,Nat.cast_mul,mul_assoc]

def norm1 (S : Finset (Fin m)) (L V : Fin m → R) :=
  ∑ i ∈ S,V i*∏ t ∈ S.erase i,L t

def norm2 (S : Finset (Fin m)) (L V : Fin m → R) :=
  ∑ i ∈ S,∑ j ∈ S.erase i,V i * V j * ∏ t ∈ (S.erase i).erase j,L t

structure Columns (a r : ℕ) (D E : Op) (f : Fin m → RTree) (L V : Fin m → R) : Prop where
  head : Action a r D
  next : Action a r E
  val : ∀ i, (f i).order=a
  free : ∀ i, D (f i).Q=L i
  paid : ∀ i, E (f i).Q=V i
  free_fixed : ∀ i,D (L i)=0
  paid_fixed : ∀ i,D (V i)=0
  twice : ∀ i,E (V i)=0

variable (q : Columns a r D E f L V)
include q

theorem Columns.single (he : S.card=n+1) :
    (D^n) (E (∏ i ∈ S,(f i).Q))=n.factorial*norm1 S L V := by
  rw [q.next.prod,map_sum,norm1,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [q.paid i,q.head.constant (q.paid_fixed i),
    q.head.exhaust q.free q.free_fixed (by rw [card_erase_of_mem hi,he,Nat.add_sub_cancel])]
  ring

theorem Columns.double (he : S.card=n+2) :
    (D^n) (E (E (∏ i ∈ S,(f i).Q)))=n.factorial*norm2 S L V := by
  rw [q.next.prod,map_sum,map_sum,norm2,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [q.paid i,q.next.leibniz,q.twice i,zero_mul,zero_add,q.head.constant (q.paid_fixed i),
    q.single (by rw [card_erase_of_mem hi,he];omega),norm1,
    ← mul_assoc,mul_comm (V _),mul_assoc]
  congr 1
  rw [mul_sum]
  simp only [mul_assoc]

theorem Columns.one (hm : 3 ≤ m) (hf : univ.val.map f=l) :
    (D^(m-2)) (pderiv a (E (forest l))) =
      (m-2).factorial*∑ i,norm1 (univ.erase i) L V := by
  rw [← q.next.top,← Pairing.part_apply,(Action.atom a r a).of_forest hf,map_sum,map_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Pairing.part_apply,top_deriv (q.val i),one_mul,q.single (by simp;omega)]

theorem Columns.two (hm : 3 ≤ m) (hf : univ.val.map f=l) :
    (D^(m-3)) (pderiv a (E (E (forest l)))) =
      (m-3).factorial*∑ i,norm2 (univ.erase i) L V := by
  rw [← q.next.top,← q.next.top,← Pairing.part_apply,(Action.atom a r a).of_forest hf,
    map_sum,map_sum,map_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Pairing.part_apply,top_deriv (q.val i),one_mul,q.double (by simp;omega)]

end StanleyM3.Cross
