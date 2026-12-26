module
public import StanleyM3.Cross.Factors

/-! A polynomial in an open-closed weight interval of length a is recovered
from its restriction to the hyperplane x+1+z=0. Any nonzero multiple of
x+1+z has weight span at least a. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

variable {a m s c k w i j n e r : ℕ} {l h u v t : Multiset RTree} {x y z : RTree}
variable {A B F G : R}

def Band (d a : ℕ) (F : R) : Prop :=
  Agree (d+1) F 0 ∧ (wt F).natDegree ≤ d+a

theorem Band.sub (h : Band n a F) (g : Band n a G) : Band n a (F-G) := by
  refine ⟨by simpa only [sub_zero] using h.1.sub g.1,?_⟩
  rw [map_sub]
  exact (natDegree_sub_le ..).trans (max_le h.2 g.2)

theorem Band.add (h : Band n a F) (g : Band n a G) : Band n a (F+G) := by
  refine ⟨by simpa only [add_zero] using h.1.add g.1,?_⟩
  rw [map_add]
  exact natDegree_add_le_of_degree_le h.2 g.2

theorem Band.neg (h : Band n a F) : Band n a (-F) :=
  ⟨h.1.vanish_neg,by rw [map_neg,natDegree_neg];exact h.2⟩

theorem Band.of_pure (h : Pure i F) (hl : n < i) (hh : i ≤ n+a) : Band n a F := by
  refine ⟨agree_zero.mpr (fun j hj => layer_pure_zero h (by omega)),?_⟩
  rw [h]
  exact (natDegree_C_mul_X_pow_le ..).trans hh

theorem width (hr : 0 < r) (hr' : r < a) :
    layer (p a + (1+p r)) 0 = 1 ∧ (wt (p a+(1+p r))).natDegree = a := by
  have hp : ∀ i : ℕ, (wt (p i)).natDegree = i := fun i => by
    rw [wt_p,natDegree_C_mul_X_pow _ _ (zp i).ne_zero]
  constructor
  · simp [layer,show 0 ≠ r by omega,show 0 ≠ a by omega]
  rw [map_add,natDegree_add_eq_left_of_natDegree_lt, hp]
  rw [map_add,map_one,add_comm,natDegree_add_one,hp,hp]
  exact hr'

theorem Band.recover (hf : Band n a F) (hr : 0 < r) (hr' : r < a)
    (hz : subst a (-(1+p r)) F = 0) : F = 0 := by
  have hd := sub_dvd_eval_sub (p a) (-(1+p r)) (mark a F)
  rw [mark_eval,mark_eval,HighCol.subst_self,hz,sub_zero,sub_neg_eq_add] at hd
  obtain ⟨G,rfl⟩ := hd
  by_contra hn
  obtain ⟨h₀,h₁⟩ := width hr hr'
  have hs : Starts 0 (p a+(1+p r)) := starts_zero.mpr (h₀.trans_ne one_ne_zero)
  have hg := right_ne_zero_of_mul hn
  have hc := hf.1.le_first hn
  rw [(hs.mul (starts hg)).first_eq,zero_add] at hc
  have hb := hf.2
  rw [map_mul,natDegree_mul (wt_ne hs.ne) (wt_ne hg),h₁] at hb
  have hx : G = 0 := (starts hg).1.eq_of_bound (by omega) (by simp;omega)
  exact hg hx

theorem Band.unique (hf : Band n a F) (hg : Band n a G) (hr : 0 < r) (hr' : r < a)
    (he : subst a (-(1+p r)) F = subst a (-(1+p r)) G) : F = G :=
  sub_eq_zero.mp ((hf.sub hg).recover hr hr' (by rw [map_sub,he,sub_self]))

end StanleyM3.Cross
