module
public import StanleyM3.Three.EdgeMix

@[expose] public section
noncomputable section
namespace StanleyM3.Triangle
open Polynomial Finset RTree M3 StanleyM3.Path StanleyM3.Disjoint
open MvPolynomial (pderiv)
open scoped Classical
variable {a m s c k i j n r e g b z : ℕ} {l h u v T : Multiset RTree} {x y : RTree}
variable {B A : RTree → Series} {F G U : RTree → ℚ[X]}

/-- The same coefficients work on both lists and for every pair of rows. -/
def Generated (T : Multiset RTree) (r n : ℕ) (F : RTree → ℚ[X]) : Prop :=
  ∃ c : ℕ → ℚ[X], ∀ x∈T, ∀ y∈T, F x-F y =
    ∑ i ∈ range n,c i*(deriv r x - deriv r y).coeff i

theorem Generated.common (h : Common T F) : Generated T r n F :=
  ⟨fun _ => 0,fun x hx y hy => by simp [h x hx y hy]⟩

theorem Generated.basis (hi : i<n) : Generated T r n (fun x => (deriv r x).coeff i) := by
  refine ⟨fun j => if i=j then 1 else 0,fun x _ y _ => ?_⟩
  simp [ite_mul,hi]

theorem Generated.eq (h : Generated T r n F) (he : ∀ x∈T,G x=F x) : Generated T r n G := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun x hx y hy => by rw [he _ hx,he _ hy,hc _ hx _ hy]⟩

theorem Generated.add (h : Generated T r n F) (h' : Generated T r n G) :
    Generated T r n (fun x => F x + G x) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := h'
  refine ⟨fun i => c i+d i,fun x hx y hy => ?_⟩
  rw [add_sub_add_comm,hc _ hx _ hy,hd _ hx _ hy,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => (add_mul ..).symm

theorem Generated.scale (h : Generated T r n F) (a : ℚ[X]) :
    Generated T r n (fun x => a*F x) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun i => a*c i,fun x hx y hy => ?_⟩
  simp only [← mul_sub,hc x hx y hy,mul_sum,mul_assoc]

theorem Generated.sum {ι : Type} (s : Finset ι) {f : ι → RTree → ℚ[X]}
    (hc : ∀ i ∈ s,Generated T r n (f i)) :
    Generated T r n (fun x => ∑ i∈s,f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty];exact .common (fun _ _ _ _ => rfl)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hc i (mem_insert_self ..)).add (ih (fun j hj => hc j (mem_insert_of_mem hj)))

theorem Generated.sub (h : Generated T r n F) (h' : Generated T r n G) :
    Generated T r n (fun x => F x-G x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (h'.scale (-1))

theorem Generated.more (h : Generated T r n F) (hi : n ≤ j) : Generated T r j F := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun p => if p<n then c p else 0,fun x hx y hy => ?_⟩
  rw [hc x hx y hy]
  simp only [ite_mul,zero_mul,← sum_filter]
  have hh : (range j).filter (· < n)=range n := by
    ext t
    simp only [mem_filter,mem_range]
    omega
  rw [hh]

end StanleyM3.Triangle
