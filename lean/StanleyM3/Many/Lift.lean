module
public import StanleyM3.Many.RowPoly

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w w' : T}
open Moments

variable {α β γ : ℚ}
variable (q : Grid x y z ρ f n)
include q

theorem Grid.root (h : i ≠ j) (hs : slope x y z ρ i j = 0) :
    ∃ a b : T, a.coeff 0=0 ∧ b.coeff 0 ≠ 0 ∧ Many.factor x y z a b i j=0 := by
  obtain ⟨A,hA⟩ := (q.atY h).dvd
  obtain ⟨B,hB⟩ := (q.atX h).dvd
  refine ⟨-A,B,?_,?_,by rw [Many.factor,hA,hB];ring⟩
  · have he := (q.regular h).coeff
    rw [hs,zero_mul,hA,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self] at he
    rw [coeff_neg,he,neg_zero]
  have hne := q.neX h
  rwa [hB,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self] at hne

theorem Grid.high_row {a b : T} (i : Fin m) (hb : b.coeff 0 ≠ 0)
    (h : Van (f+n) (row x y z a b i)) :
    Van (n+∑ j ∈ univ.erase i,ρ i j) (∏ j ∈ univ.erase i,Many.factor x y z a b i j) := by
  have h' := h.mul (Van.prod (S:=univ.erase i) (k:=ρ i) (f:=fun j => x i-x j)
    (fun _ hj => q.atX (mem_erase.mp hj).1.symm))
  rw [row_cross,add_assoc] at h'
  exact ((q.den i).cancel q.initial h').cancel_unit hb

theorem Grid.only (h : i ≠ j) {a b : T} (ha : a.coeff 0=0) (hb : b.coeff 0 ≠ 0)
    (hs : ∀ l, l ≠ i → l ≠ j → slope x y z ρ i l ≠ 0)
    (hr : Van (f+n) (row x y z a b i)) :
    Van (n+ρ i j) (Many.factor x y z a b i j) := by
  have hh := q.high_row i hb hr
  have he : j ∈ univ.erase i := mem_erase.mpr ⟨h.symm,mem_univ _⟩
  rw [← sum_erase_add _ _ he,← prod_erase_mul _ _ he,add_left_comm] at hh
  let S := omitTwo i j
  have hu := Term.prod (S:=S) (k:=ρ i) (f:=Many.factor x y z a b i)
    (b:=fun l => (a.coeff 0+b.coeff 0*slope x y z ρ i l)*(x i-x l).coeff (ρ i l))
    (fun _ hl => q.factor a b (mem_erase.mp (mem_of_mem_erase hl)).1.symm)
  refine hu.cancel (prod_ne_zero_iff.mpr ?_) hh
  intro l hl
  rw [ha,zero_add]
  have h₁ := (mem_erase.mp (mem_of_mem_erase hl)).1
  exact mul_ne_zero (mul_ne_zero hb (hs l h₁ (mem_erase.mp hl).1)) (q.neX h₁.symm)


omit q in
theorem Rigid.lift (p : Rigid x y z ρ f n) (hy : ∃ i, value y i ≠ 0) (i : Fin m) :
    ∃ j, i ≠ j ∧ Van (n+ρ i j) (delta y z i + delta y z j) := by
  have hc := p.chords hy
  obtain ⟨j,hj,hs⟩ := hc.opposite i
  obtain ⟨a,b,ha,hb,hh⟩ := p.root hj hs
  have hr := p.row_equal a b j i
  rw [show row x y z a b i=0 from prod_eq_zero (mem_univ j) hh,sub_zero] at hr
  have hx := p.only hj.symm ha hb (by
    intro l hlj hli e
    exact hli (hc.distinct hlj.symm hj.symm (by rw [p.antisymm hj,hs,e,neg_zero]))) hr
  rw [p.pair hj.symm] at hx
  refine ⟨j,hj,Van.cancel_unit (p:=b) ?_ hb⟩
  rw [show b*(delta y z i+delta y z j) = factor x y z a b i j + factor x y z a b j i by
    unfold factor delta;ring,hh,zero_add]
  exact hx

theorem Grid.opposite (hi : value (delta y z) i ≠ 0) :
    ∃ j, i ≠ j ∧ Van (n+ρ i j) (delta y z i+delta y z j) := by
  obtain ⟨α,β,hc,hs⟩ := q.center
  have p : Rigid x (trim x y α β) (trim x z α β) ρ f n :=
    ⟨q.shear α β,hc,fun {i j} => hs i j⟩
  have hy : ∃ i, value (trim x y α β) i ≠ 0 := by
    refine ⟨i,fun he => hi ?_⟩
    rw [← trim_delta x y z α β]
    rw [show value (delta (trim x y α β) (trim x z α β)) i =
      value (trim x y α β) i - value (trim x z α β) i from coeff_sub ..,p.negative,he]
    ring
  simpa only [trim_delta] using p.lift hy i

end StanleyM3.Many
