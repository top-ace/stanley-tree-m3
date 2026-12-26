module
public import StanleyM3.Pairing.InverseOrth

/-! Expand inversion around the common prefix. Multiplying by a
label raises the quadratic remainder to precisely weight 3k. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {f g : RTree → R}

theorem bracket_agree (he : ∀ x ∈ l+h, Agree n (f x) (g x)) :
    Agree n (bracket l h f) (bracket l h g) :=
  (Agree.summed (fun _ hx => he _ (Multiset.mem_add.mpr (.inl hx)))).sub
    (Agree.summed (fun _ hx => he _ (Multiset.mem_add.mpr (.inr hx))))

theorem bracket_weight (he : ∀ x ∈ l+h, WeightAt (f x) n (g x)) :
    WeightAt (bracket l h f) n (bracket l h g) := by
  have ht (t : Multiset RTree) (hs : ∀ z ∈ t, z ∈ l+h) :
      WeightAt (t.map f).sum n (t.map g).sum := by
    refine ⟨sum_low (fun _ hz => (he _ (hs _ hz)).low),?_⟩
    rw [sum_layer]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun _ hz => (he _ (hs _ hz)).value)
  exact (ht l (fun _ hz => Multiset.mem_add.mpr (.inl hz))).sub
    (ht h (fun _ hz => Multiset.mem_add.mpr (.inr hz)))

theorem exact_weight (he : Agree i F G) (hy : WeightAt G n B) (hi : n < i) :
    WeightAt F n B := ⟨(he.mono hi.le).trans hy.low,(he n hi).trans hy.value⟩

theorem inverse_expand (x : RTree) (A B : R) (n : ℕ) :
    Agree n (B*x.Q)
      (B*((x.Q-A)^2*invPoly n x) - A^2*(B*invPoly n x) + (2*A)*B) := by
  rw [agree_iff,show B*x.Q-(B*((x.Q-A)^2*invPoly n x)-A^2*(B*invPoly n x)+(2*A)*B) =
    (invPoly n x*x.Q-1)*(B*(2*A-x.Q)) by ring,map_mul]
  exact dvd_mul_of_dvd_left (agree_iff.mp (inv_identity n x)) _

namespace Unmatched
variable (w : Unmatched a 3 s k l h u)
include w

theorem theta_sum : bracket l h (label k) = 0 := by
  rw [bracket,sub_eq_zero,← sel_one,← sel_one,w.toGamma.sel (by decide)]

theorem orth_theta :
    WeightAt (bracket l h (fun x => label k x * x.Q)) (3*k) (3*labelDelta k l h) := by
  obtain ⟨x,hx⟩ := w.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  have ha := w.narrow
  let A := initial x.P k
  let Y := invPoly (a+k)
  let f := fun z => label k z*((z.Q-A)^2*Y z)
  have hu : WeightAt (bracket l h f) (3*k) (bracket l h (fun z => label k z^3)) := by
    apply bracket_weight
    intro z hz
    have he := (weight_pure (layer_pure z.P k)).mul
      ((weight_power (initial_shift w.toGamma hx' hz) 2).mul (WeightAt.start (Y z)))
    rw [show layer (Y z) 0 = 1 from inv_const (by omega) _,mul_one,
      show k+(2*k+0) = 3*k by omega,← show label k z = layer z.P k from rfl,
      ← pow_succ'] at he
    exact he
  rw [w.last_power] at hu
  norm_num at hu
  refine exact_weight (i := a+k) ?_ hu (by omega)
  have hh := bracket_agree (l := l) (h := h)
    (f := fun z => label k z * z.Q)
    (g := fun z => f z - A^2*(label k z * Y z) + (2*A)*label k z)
    (fun z _ => inverse_expand z A (label k z) (a+k))
  rw [bracket_add,bracket_sub,bracket_scale,bracket_scale,w.theta_sum,mul_zero,add_zero] at hh
  apply hh.trans
  simpa only [sub_zero] using (Agree.refl (a+k) (bracket l h f)).sub (w.inverse_theta.vanish_right (A^2))

end Unmatched
end StanleyM3.Pairing

