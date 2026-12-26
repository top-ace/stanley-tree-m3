module
public import StanleyM3.Gamma.ShortSpan

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open StanleyM3.Path (Present upper CommonUpper)

theorem factor_bracket (l h : Multiset RTree) (f : RTree → R) (B : R) :
    bracket l h (fun z => B*f z) = B*bracket l h f :=
  (bracket_apply (AddMonoidHom.mulLeft B) l h f).symm

namespace Gate
variable (p : Gate g x y q w b j)
include p

theorem pair_slope (i : Fin m) : Agree q (slope (a-j) (y i)) (slope (a-j) (x i)) := by
  rw [← agree_sub,p.pair_diff,Path.extra_eq (p.paired i),sub_self,add_zero,agree_sub]
  rcases p.early.eq_or_lt with he|he
  · rw [he]
    exact fun _ hi => (Path.upper_low _ hi).trans (Path.upper_low _ hi).symm
  have hh : label j (y i) = label j (x i) := p.pair_agree i j he
  rw [hh];exact Agree.refl _ _

theorem access (hs : Stage a m s k j e l h u) : Access g j e w := by
  let i : Fin m := ⟨0,by have := g.three;omega⟩
  refine ⟨hs,p.improve hs.price_a i (p.tail_cost p.half i ?_) (fun j => hs.cross (p.memL i) (p.memR j))⟩
  intro d hd
  rcases hd.eq_or_lt with rfl|hd
  · exact (p.pair_slope i).mono (Nat.sub_le ..)
  rw [p.matched_mark p.prior (by have := p.half;omega) (by omega) (hd.trans_le p.early)]
  exact Agree.refl _ _

theorem paid : Access g j k w := p.access
  ⟨g.toGamma,p.past.le,p.half,le_refl _,p.prior,fun _ _ _ _ => by
    rw [Nat.sub_self];intro _ h;omega⟩

theorem test (i : ℕ) :
    Agree (w-k) (bracket l h (fun t => label k t^i*(slope (a-j) t * rem k t))) 0 := by
  let H := p.paid
  let f := fun t => shift k * slope (a-j) t
  have hf : Supports a j k (l+h) f := H.stage.last_column.congr (fun z hz => by
    rw [Path.E_eq (g.maximal _ hz)];rfl)
  have hh : Agree w (bracket l h (fun t => label k t^i*(f t * rem k t))) 0 := by
    apply mixed_test
    intro z v
    have ht := shifted_powers g H.stage H.cost (((H.drops (.inl p.past)).plus
      ((H.stage.theta (.inl p.past)).scale (low_const _ z))).plus (hf.scale (low_const _ v))) (1+i+1)
    simp only [← drop_eq,shifted,add_assoc] at ht ⊢
    exact ht
  apply shift_strip (shift_pure k) (shift_ne k)
  rw [← factor_bracket]
  simp only [f,mul_assoc,mul_left_comm,mul_comm] at hh ⊢
  exact hh

theorem slopes_affine (hn : n < k) :
    Span (pts k x) 1 (entries (slope (a-j) ∘ x) n) := by
  apply p.short_solve hn
  intro d hd r hr
  have hl : q+d+k*r < w-k := by
    have := Nat.mul_le_mul_left k (show r+2 ≤ m-1 by omega)
    rw [Nat.mul_add,mul_comm k (m-1)] at this
    have := p.order
    omega
  have hs := compare_rows p.toMatching (F:=fun z => slope (a-j) z * rem k z) (p.test r) hl
  refine Eq.trans (sum_congr rfl fun t _ => ?_) hs
  have he := mul_vanish (rem_low (k:=k) (z:=y t) (by
    rw [g.right _ (p.memR _)]; have := g.short;omega)) (p.pair_slope t)
  simp only [Function.comp_apply,gapVec,mul_sub,entry_sub]
  have hv := he (q+d) (by omega)
  rw [mul_comm (rem k (y t)),mul_comm (rem k (y t))] at hv
  simp only [entry,hv]

end Gate

end StanleyM3.Gamma
