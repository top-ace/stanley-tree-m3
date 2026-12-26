module
public import StanleyM3.Triangle.Diagonal

@[expose] public section
noncomputable section
namespace StanleyM3.Triangle
open Polynomial Finset RTree M3 StanleyM3.Path StanleyM3.Disjoint
open MvPolynomial (pderiv)
open scoped Classical
variable {a m s c k i j n r e g b z : ℕ} {l h u v T : Multiset RTree} {x y : RTree}

/-- Differences are expressed using the lower original linear slices
with their powers of t retained. No Laurent coefficient occurs. -/
def Expansion (T : Multiset RTree) (r n : ℕ) (A : RTree → Series) : Prop :=
  ∃ c : ℕ → Series, ∀ x∈T, ∀ y∈T, A x-A y =
    ∑ i∈range n,c i*(C ((deriv r x-deriv r y).coeff i)*X^i)

variable {A B : RTree → Series} {F : RTree → ℚ[X]}

theorem Generated.expansion (h : Generated T r n F) (hj : n≤j+1) :
    Expansion T r n (fun x => C (F x)*X^j) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun i => C (c i)*X^(j-i),fun x hx y hy => ?_⟩
  dsimp only
  rw [← sub_mul,← map_sub,hc _ hx _ hy,map_sum,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [map_mul,mul_mul_mul_comm (C (c i)) (X^_),← pow_add,Nat.sub_add_cancel (by omega)]

theorem Expansion.add (h : Expansion T r n A) (h' : Expansion T r n B) :
    Expansion T r n (fun x => A x+B x) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := h'
  refine ⟨fun i => c i+d i,fun x hx y hy => ?_⟩
  rw [add_sub_add_comm,hc _ hx _ hy,hd _ hx _ hy,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => (add_mul ..).symm

theorem Expansion.more (h : Expansion T r i A) (hi : i≤n) :
    Expansion T r n A := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun j => if j < i then c j else 0,fun x hx y hy => ?_⟩
  rw [hc x hx y hy]
  simp only [ite_mul,zero_mul,← sum_filter]
  have hh : (range n).filter (· < i)=range i := by
    ext t
    simp only [mem_filter,mem_range]
    omega
  rw [hh]

theorem Expansion.sum (S : Finset ℕ) {f : ℕ → RTree → Series}
    (h : ∀ i∈S, Expansion T r n (f i)) : Expansion T r n (fun x => ∑ i∈S, f i x) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,fun _ _ _ _ => by simp⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))


theorem Expansion.ext (h : Expansion T r n A) (he : ∀ x∈T,B x=A x) :
    Expansion T r n B := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun x hx y hy => by rw [he x hx,he y hy,hc _ hx _ hy]⟩

def adjusted (r j n : ℕ) (x : RTree) :=
  ordinaryD r j x-C ((deriv r x).coeff n)*X^n

theorem collect (hs : ∀ x∈T,x.order=a) (hr : 0<r) (hj : r≤j) (ha : n+r+j=a)
    (he : r<j → Common T (fun x => (deriv j x).coeff n))
    (hm : ∀ t ≤ n, Through T r t (Disjoint.mix r j)) :
    Expansion T r n (adjusted r j n) := by
  have hp (x : RTree) (hx : x∈T) : (adjusted r j n x).natDegree < n+1 := by
    unfold adjusted
    apply lt_of_le_of_lt (natDegree_sub_le ..)
    refine max_lt ((ordinary_bound (hs x hx) ..).trans_lt (by omega)) ?_
    exact (natDegree_C_mul_le ..).trans_lt (by rw [natDegree_X_pow];omega)
  suffices h : Expansion T r n (fun x => ∑ t∈range (n+1),C ((adjusted r j n x).coeff t)*X^t) from
    h.ext fun x hx => as_sum_range_C_mul_X_pow' _ (hp x hx)
  apply Expansion.sum
  intro t ht
  have hh := mem_range.mp ht
  rcases (Nat.le_of_lt_succ hh).eq_or_lt with h|h
  · subst t
    apply Generated.expansion _ (by omega)
    apply (diagonal hs hr hj ha he (hm _ le_rfl)).eq
    intro x hx
    rw [adjusted,coeff_sub,coeff_C_mul_X_pow,ite_eq_left rfl]
  apply Expansion.more (i:=t+1) _ h
  apply Generated.expansion _ le_rfl
  apply ((hm (t+1) h t (Nat.lt_succ_self _)).scale (factor r j)).eq
  intro x hx
  rw [adjusted,coeff_sub,coeff_C_mul_X_pow,ite_eq_right h.ne,sub_zero,ordinaryD,coeff_C_mul]

end StanleyM3.Triangle
