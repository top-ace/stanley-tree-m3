module
public import StanleyM3.Many.Window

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
variable {x' y' z' : Fin m → T} {a b : T}
  (q : Window x y z ρ u n)
include q

theorem Window.yz_low (i j : Fin m) : Van u (y i-z j) := by
  have hv (a b : Fin m) (h : a ≠ b) := (q.yz a b h).down (q.between a b h)
  by_cases h : i=j
  · subst j
    obtain ⟨a,ha,b,hb,h₁⟩ := one_lt_card.mp (show 1 < (univ.erase i).card by
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];have := q.size;omega)
    exact ((hv i a (mem_erase.mp ha).1.symm).trans (hv b a h₁.symm).symm).trans
      (hv b i (mem_erase.mp hb).1)
  exact hv i j h

theorem Window.coordinates :
    ∃ (a b : T) (x' y' z' : Fin m → T), (∀ i, x i = a+X^u*x' i) ∧ (∀ i, y i = b+X^u*y' i) ∧
      (∀ i, z i = b+X^u*z' i) := by
  let l : Fin m := ⟨0,by have := q.size;omega⟩
  have hh (i : Fin m) : Van u (x i-x l) := by
    by_cases h : i=l
    · rw [h,sub_self]; exact .zero _
    exact (q.xx i l h).down (q.between i l h)
  choose x' hx using (fun i => (hh i).dvd)
  choose y' hy using (fun i => (q.yz_low i l).dvd)
  choose z' hz using (fun i => ((q.yz_low l i).symm.trans (q.yz_low l l)).dvd)
  exact ⟨x l,z l,x',y',z',fun i => sub_eq_iff_eq_add'.mp (hx i),
    fun i => sub_eq_iff_eq_add'.mp (hy i),fun i => sub_eq_iff_eq_add'.mp (hz i)⟩

omit q in
theorem rescale_diff {v v' : Fin m → T} (hx : ∀ i, x i = a+X^u*x' i)
    (hv : ∀ i, v i = a+X^u*v' i) (i j : Fin m) : x i-v j=X^u*(x' i-v' j) := by
  rw [hx,hv,add_sub_add_left_eq_sub,mul_sub]

theorem Window.grid (hx : ∀ i, x i = a+X^u*x' i) (hy : ∀ i, y i = b+X^u*y' i)
    (hz : ∀ i, z i = b+X^u*z' i) :
    ∃ f, Grid x' y' z' (fun i j => ρ i j-u) f n := by
  obtain ⟨i,w,t,hh,ht,hl,hs⟩ := q.first
  rw [den_shift hx hy hz] at hh
  have h₀ := hh.le ht (show Van (m*u) (X^(m*u)*den x' (delta y' z') i) from
    dvd_mul_right _ _)
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le h₀
  have hp : Projective x' y' z' f n := by
    constructor
    · intro p r w
      have hv := hl p r (p*a+r*b+X^u*w)
      rw [gap_shift hx hy hz] at hv
      exact hv.unscale
    intro p r w w'
    have hv := hs p r (p*a+r*b+X^u*w') (w-w')
    rw [show p*a+r*b+X^u*w'+X^u*(w-w')=p*a+r*b+X^u*w by ring,
      gap_shift hx hy hz,gap_shift hx hy hz,← mul_sub,add_assoc (m*u)] at hv
    exact hv.unscale
  have hn := q.precision
  have hne {i j : Fin m} (h : i ≠ j) :
      (x' i-x' j).coeff (ρ i j-u) ≠ 0 := by
    have h₁ := q.sharp i j h
    rwa [rescale_diff hx hx,coeff_X_pow_mul',ite_eq_left (q.between i j h)] at h₁
  refine ⟨f,hp,q.size,hn,fun {i j} h => by rw [q.pair i j h],?_,?_,fun h => hne h,?_,?_⟩
  · obtain ⟨l,j,h,hj⟩ := q.attained
    have he := hne h
    rw [hj,tsub_self,coeff_sub] at he
    exact ⟨l,j,sub_ne_zero.mp he⟩
  · intro i j h
    have he := q.xx i j h
    rw [rescale_diff hx hx] at he
    exact Van.unscale (by rw [Nat.add_sub_of_le (q.between i j h)];exact he)
  · intro i j h
    have he := q.yz i j h
    rw [rescale_diff hy hz] at he
    exact Van.unscale (by rw [Nat.add_sub_of_le (q.between i j h)];exact he)
  exact ((hp.one.node hn i).coeff.symm.trans hh.unscale.coeff).trans_ne ht

end StanleyM3.Many
