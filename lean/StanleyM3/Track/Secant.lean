module
public import StanleyM3.Track.Rescale

/-! The secant identity holds through the full test precision. The
top surviving moment is independent of the omitted node set up to
that precision. No inversion of a nonconstant polynomial is needed. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Track
open Polynomial Finset StanleyM3.Many
open scoped Classical
variable {m n k a b c d e f r h u g w W : ℕ}
variable {i j l : Fin m}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {x y z : Fin m → T} {D L : Fin m → T}
variable {p q t : T} {α β γ : ℚ}

def front (x D : Fin m → T) (r : ℕ) := moments x D (m-r)

theorem erase_level (h : Tests x D f n r) {S : Finset (Fin m)} (hk : k+S.card+r=m) :
    Van (f+n) (eraseSum x D S k - front x D r) := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    rw [erase_empty,front,show m-r=k by simp at hk;omega,sub_self]
    exact .zero _
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at hk
    rw [erase_step _ _ _ hi,sub_right_comm]
    exact (ih (by omega)).sub ((h.erase_low (by omega : k+S.card+r<m)).left _)

theorem secant (h : Tests x D f n 1) (h₂ : Tests x (fun i => D i*L i) f n 2)
    (hij : i ≠ j) :
    Van (f+n) ((L i-L j)*front x D 1 -
      (x i-x j)*front x (fun i => D i*L i) 2) := by
  have ht := card_omit hij
  have hd := erase_level h (S:=univ.erase i) (k:=0) (by
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin];omega)
  rw [erase_den] at hd
  have hh := erase_level h₂ (S:=omitTwo i j) (k:=0) (by omega)
  have hv := h.erase_low (S:=omitTwo i j) (k:=0) (by omega)
  have hs := ((hh.sub (hv.left (L j))).left (x i-x j)).sub (hd.left (L i-L j))
  convert hs using 1
  linear_combination -(split_secant x D L hij)

theorem means (g : Grid x y z ρ f n) :
    ∃ U V : T, U.coeff 0 ≠ 0 ∧
      ∀ i j, Van n ((mid y z i-mid y z j)*U - (x i-x j)*V) := by
  obtain ⟨U,hU⟩ := (g.one.all (m-1)).dvd
  obtain ⟨V,hV⟩ := (g.two.all (m-2)).dvd
  refine ⟨U,V,?_,fun i j => ?_⟩
  · have he := g.initial
    rwa [lead,edge,hU,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self] at he
  by_cases hij : i=j
  · rw [hij,sub_self,sub_self,zero_mul,zero_mul,sub_self];exact .zero _
  have he := secant g.one g.two hij
  rw [front,front,hU,hV,mul_left_comm _ (X^f),mul_left_comm (x i-x j) (X^f),← mul_sub] at he
  exact he.unscale

end StanleyM3.Track
