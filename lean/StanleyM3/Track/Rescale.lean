module
public import StanleyM3.Track.Pencil

/-! For each admissible scale the off-diagonal orders give the
precision of a complete product. A single diagonal term fixes the
order used in all translated comparisons. -/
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

def CrossAt (ρ : Fin m → Fin m → ℕ) (c : ℕ) (A A' : Fin m → T) :=
  ∀ i j, i ≠ j → Van (ρ i j+c) (A i-A' j)

def costs (ρ : Fin m → Fin m → ℕ) (c : ℕ) (i j : Fin m) := ρ i j+c

theorem times_sub (E : Fin m → T) (c : ℕ) (i j : Fin m) :
    times c E i-times c E j = X^c*(E i-E j) := by rw [times,times,mul_sub]

theorem line_prod {t : ℚ} (he : ∀ i j, i ≠ j → Van (ρ i j+c) (times c E i-times c E j))
    (hc : CrossAt ρ c A A') (hp : Term k (A i-A' i) t) (z : T) :
    Van (k+localSum (costs ρ c) i) (atLine A A' E B B' i (X^c*z) 0) := by
  rw [atLine,← mul_prod_erase _ _ (mem_univ i),sub_self,mul_zero,add_zero,zero_mul,add_zero]
  apply hp.low.mul
  apply Van.prod (k:=costs ρ c i)
  intro j hj
  have hn := (mem_erase.mp hj).1.symm
  rw [zero_mul,add_zero,mul_comm (X^c),mul_assoc,← times_sub]
  exact (hc i j hn).add ((he i j hn).left _)

variable (H : Network k d e u w W A A' E B B' Z J ρ)
include H

theorem scaled (c : ℕ) (i j) (hn : i ≠ j) :
    Van (ρ i j+c) (times c E i-times c E j) ∧
    (times c E i-times c E j).coeff (ρ i j+c) ≠ 0 := by
  have hh := H.e_order i j hn
  rw [times_sub,coeff_X_pow_mul]
  exact ⟨by rw [add_comm];exact Van.scale hh.1 c,hh.2⟩

theorem window (hc : c ≤ k) (hp : CrossAt ρ c A A') :
    Window (times c E) A A' (costs ρ c) (u+c) (u+c) := by
  have h₀ := H.pos.trans_le H.low
  refine ⟨H.size,by omega,by omega,fun i j _ => by rw [costs,costs,H.symm],
    fun i j hn => Nat.add_le_add_right (H.between i j hn).1 _,?_,
    fun i j h => (scaled H c i j h).1,fun i j h => (scaled H c i j h).2,hp,?_⟩
  · obtain ⟨i,j,hij,he⟩ := H.achieved
    exact ⟨i,j,hij,by rw [costs,he]⟩
  obtain ⟨i,_,_,_⟩ := H.achieved
  obtain ⟨s,t,ht,ht'⟩ := first_term (sub_ne_zero.mpr (H.unequal i))
  have he (i j) (h : i ≠ j) := (scaled H c i j h).1
  obtain ⟨r,hr,hr'⟩ := den_term (ρ:=costs ρ c) (he i)
    (fun j h => (scaled H c i j h).2) ht ht'
  have hv := H.firstColumn i c (s+localSum (costs ρ c) i) hc (line_prod he hp ht)
  have hv' (a w : T) : Van (s+localSum (costs ρ c) i)
      ((gap (times c E) A A' a 1).eval w) := by
    have h₁ (F : Fin m → T) : times 0 F=F := by funext j;simp [times]
    have hh := main_power (c:=c) A A' E B B' w a
    rw [h₁,h₁] at hh
    rw [hh]; exact (hv _ _).left _
  exact ⟨i,_,r,hr,hr',pencil_all hv',fun a b t d => translate hv' a b t d _⟩


theorem raised (hc : c≤k) (hh : ∀ i j, Van (u+c) (A i-A' j)) : CrossAt ρ c A A' := by
  induction c with
  | zero =>
    intro i j h
    rw [Nat.add_zero]
    exact (H.uniform i j).down ((H.between i j h).2.le.trans H.base)
  | succ c ih =>
    have ht := window H (c:=c) (by omega) (ih (by omega)
      (fun i j => (hh i j).down (by omega)))
    intro i j h
    exact ht.improve (fun _ _ => hh _ _) h

theorem open_at (hu : u≤n) (hc : n≤u+k) (hh : ∀ i j, Van n (A i-A' j)) :
    Window (times (n-u) E) A A' (costs ρ (n-u)) n n := by
  have he : n-u≤k := by omega
  have hr := window H he (raised H he (fun i j => (hh i j).down (by omega)))
  rwa [Nat.add_sub_of_le hu] at hr

omit H in
/-- Opposite diagonal increments at the second scale. -/
theorem opposite (q : Network k d e u w W A A' E B B' Z J ρ)
    (h : ∀ i j, Van (k+e) (A i-A j)) {i : Fin m}
    (hi : (A i-A' i).coeff (k+e)≠0) :
    ∃ j, i≠j ∧ Van (ρ i j+(k+e)+1) ((A i-A' i)+(A j-A' j)) := by
  have := q.wide
  have := q.base
  have := q.pos
  have := q.low
  have ht := open_at q (n:=k+e) (by omega) (by omega)
    (fun i j => (h i j).trans (q.start j))
  obtain ⟨j,hj,he⟩ := ht.opposite hi
  refine ⟨j,hj,he.down ?_⟩
  unfold costs;omega

end StanleyM3.Track
