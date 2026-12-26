module
public import StanleyM3.Interpolation.Direction

/-! Integral Newton interpolation from weighted tests. A common
divisor of all weighted evaluations is recovered one node at a time.
The argument works even when every node has the same residue. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Direction
open Finset Polynomial
open scoped Classical

variable {m : ℕ} {i : Fin m} {S : Finset (Fin m)}
variable {R : Type*} [CommRing R] [IsDomain R] {x d b : Fin m → R} {a h : R} {P : R[X]}

def Tested {R : Type*} [CommRing R] (x d : Fin m → R) (a : R) :=
  ∀ Q : R[X],a ∣ ∑ i,d i*Q.eval (x i)

def Exact {R : Type*} [CommRing R] (x d : Fin m → R) (a : R) :=
  ∀ i,∃ u : R,IsUnit u ∧ d i*(∏ j∈univ.erase i,(x i-x j))=a*u

omit [IsDomain R] in
theorem isolate (ht : Tested x d a) (hb : Tested x (fun i => d i*b i) (a*h))
    (hp : ∀ j∈S,b j=h*P.eval (x j)) (i : Fin m) :
    a*h ∣ d i*(b i-h*P.eval (x i))*(∏ j∈(univ.erase i) \ S,(x i-x j)) := by
  let Q := Lagrange.nodal ((univ.erase i) \ S) x
  have hv : a*h ∣ ∑ j,d j*(b j-h*P.eval (x j))*Q.eval (x j) := by
    have hh := mul_dvd_mul (ht (P*Q)) (dvd_refl h)
    convert dvd_sub (hb Q) hh using 1
    rw [sum_mul,← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [eval_mul];ring
  rw [sum_eq_single_of_mem i (mem_univ _)] at hv
  · rw [show Q=Lagrange.nodal ((univ.erase i) \ S) x from rfl,Lagrange.eval_nodal] at hv
    exact hv
  intro j hj hn
  by_cases hS : j∈S
  · rw [hp j hS,sub_self,mul_zero,zero_mul]
  have hz : j∈(univ.erase i) \ S := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hn,hj⟩,hS⟩
  rw [show Q.eval (x j)=0 from Lagrange.eval_nodal_at_node hz,mul_zero]

theorem next_value (ha : a≠0) (hd : Exact x d a)
    (ht : Tested x d a) (hb : Tested x (fun i => d i*b i) (a*h))
    (hp : ∀ j∈S,b j=h*P.eval (x j)) (hi : i∉S) :
    ∃ c, b i-h*P.eval (x i)=h*c*(Lagrange.nodal S x).eval (x i) := by
  obtain ⟨u,hu,he⟩ := hd i
  obtain ⟨y,hy⟩ := isolate ht hb hp i
  obtain ⟨c,hc⟩ := (show u ∣ y from hu.dvd)
  have hs : S ⊆ univ.erase i := subset_erase.mpr ⟨subset_univ _,hi⟩
  rw [← prod_sdiff hs] at he
  refine ⟨c,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero ha hu.ne_zero)
  rw [Lagrange.eval_nodal]
  calc
    _ = (d i*(b i-h*P.eval (x i))*(∏ j∈(univ.erase i) \ S,(x i-x j)))*
        (∏ j∈S,(x i-x j)) := by rw [← he];ring
    _ = _ := by rw [hy,hc];ring

theorem interpolate (hm : 0<m) (ha : a≠0) (hd : Exact x d a)
    (ht : Tested x d a) (hb : Tested x (fun i => d i*b i) (a*h)) :
    ∃ P : R[X],P.natDegree<m ∧ ∀ i,b i=h*P.eval (x i) := by
  suffices ∀ S : Finset (Fin m),∃ P : R[X],P.natDegree≤S.card-1 ∧ ∀ j∈S,b j=h*P.eval (x j) by
    obtain ⟨P,hP,hv⟩ := this univ
    rw [card_univ,Fintype.card_fin] at hP
    exact ⟨P,by omega,fun i => hv i (mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨P,hP,hv⟩ := ih
    obtain ⟨c,hc⟩ := next_value ha hd ht hb hv hi
    refine ⟨P+C c*Lagrange.nodal S x,?_,?_⟩
    · rw [card_insert_of_notMem hi,Nat.add_sub_cancel]
      apply (natDegree_add_le ..).trans
      exact max_le (by omega) ((natDegree_C_mul_le ..).trans_eq Lagrange.natDegree_nodal)
    intro j hj
    rw [eval_add,eval_mul,eval_C,mul_add,← mul_assoc]
    rcases mem_insert.mp hj with rfl|hj
    · linear_combination hc
    rw [Lagrange.eval_nodal_at_node hj,mul_zero,add_zero,hv _ hj]

end StanleyM3.Direction
