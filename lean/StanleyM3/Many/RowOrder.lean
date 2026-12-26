module
public import StanleyM3.Many.Network

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable (q : Scene k d e u A A' E B B' Z J ρ)
include q

theorem Scene.away (h : i ≠ j) (hc : c ≤ 1) (z v : T) :
    Van (c+ρ i j) (A i-A' j+X^c*z*(E i-E j)+X^(d-1+c)*v*(B i-B' j)) := by
  have hd := (q.between i j h).2
  have hs := q.base
  have hm : Van 1 (B i-B' j) := by rw [Van,pow_one];exact q.common _ _
  rw [mul_assoc (X^c),mul_assoc (X^(d-1+c))]
  exact ((q.uniform i j).down (by omega) |>.add
    (((show Van _ _ from (q.e_order _ _ h).1).left z).scale c)).add
      (((hm.left v).scale (d-1+c)).down (by omega))

theorem Scene.row_floor (hc : c ≤ 1) (z v : T)
    (hh : Van n (A i-A' i + X^(d-1+c)*v*(B i-B' i))) :
    Van (n+(c*(m-1)+localSum ρ i)) (atLine A A' E B B' i (X^c*z) (X^(d-1+c)*v)) := by
  have he : c*(m-1)+localSum ρ i = ∑ j ∈ univ.erase i,(c+ρ i j) := by
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin,mul_comm c]; rfl
  rw [atLine,← mul_prod_erase _ _ (mem_univ i),he,sub_self,mul_zero,add_zero]
  exact hh.mul (Van.prod (k:=fun j => c+ρ i j) fun j hj =>
    q.away (mem_erase.mp hj).1.symm hc z v)


theorem Scene.first_order (hc : c ≤ 1) (hn : Van n (A i-A' i)) (w z : T) :
    Van (n+(c*(m-1)+localSum ρ i))
      ((gap (times c E) (times 0 A) (times 0 A') z 1).eval w) := by
  have := q.base
  have := q.wide
  rw [main_power _ _ _ B B']
  apply Van.left
  refine q.firstColumn i c _ (by omega) ?_ _ _
  intro t
  simpa only [mul_zero] using q.row_floor (n:=n) (i:=i) hc t 0
    (by simpa only [mul_zero,zero_mul,add_zero] using hn)

theorem Scene.second_order (hc : c ≤ 1) (hh : n ≤ e) (hn : Van n (B i-B' i)) (w z : T) :
    Van (d-1+c+n+(c*(m-1)+localSum ρ i))
      ((gap (times c E) (times (d-1+c) B) (times (d-1+c) B') z 1).eval w) := by
  have := q.base
  have := q.wide
  rw [new_power]
  apply Van.left
  apply high_marks (A:=A) (A':=A')
  refine q.secondColumn i c (d-1+c) _ (by omega) (by omega) ?_
  intro t v
  apply q.row_floor hc t v
  rw [mul_assoc]
  exact ((q.start i).down (by omega)).add ((hn.left v).scale _)


theorem Scene.d_tests (hn : Van n (A i-A' i)) :
    Tests E (delta A A') (n+localSum ρ i) 1 1 := by
  constructor
  · intro l
    exact extract_linear (q.first_order (c:=0) (by decide) hn) l (by simp)
  intro l hl
  exact extract_linear (q.first_order (c:=1) (by decide) hn) l
    (by simp only [one_mul];omega)

theorem Scene.v_tests (hh : n ≤ e) (hn : Van n (B i-B' i)) :
    Tests E (delta B B') (n+localSum ρ i) 1 1 := by
  constructor
  · intro l
    exact extract_linear (q.second_order (c:=0) (by decide) hh hn) l
      (by simp only [zero_mul];omega)
  intro l hl
  exact extract_linear (q.second_order (c:=1) (by decide) hh hn) l
    (by simp only [one_mul];omega)

theorem Scene.edge_ne {Y Y' : Fin m → T} {t : ℚ}
    (hv : Term n (Y i-Y' i) t) (ht : t≠0)
    (hp : Tests E (delta Y Y') (n+localSum ρ i) 1 1) :
    edge E (delta Y Y') (n+localSum ρ i) 1 ≠ 0 := by
  obtain ⟨_,he,he'⟩ := den_term (ρ:=ρ) (x:=E) (fun j h => (q.e_order i j h).1)
    (fun j h => (q.e_order i j h).2) hv ht
  exact ((hp.node (by decide) i).coeff.symm.trans he.coeff).trans_ne he'

theorem Scene.network : ∃ w W, Network k d e u w W A A' E B B' Z J ρ := by
  obtain ⟨i,n,t,_,hn,hv,ht⟩ := q.get_term
  obtain ⟨l,s,hd,hs⟩ := first_term (sub_ne_zero.mpr (q.unequal i))
  have hD := q.d_tests hd.low
  have hV := q.v_tests hn hv.low
  exact ⟨_,_,q,hD,hV,q.edge_ne hd hs hD,q.edge_ne hv ht hV⟩

end StanleyM3.Many
