module
public import StanleyM3.Gamma.NewtonEdge

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

variable {f : RTree → R}

theorem chord_sel (g : Data a m s k l h u) (z : ℚ) (hj : j ≤ m) :
    sel (strand k z) l j - sel (strand k z) h j =
      (chord k z l h).coeff (m-j) := by
  rw [chord,coeff_sub,lin_sel _ _ (by rw [g.lenL];omega),
    lin_sel _ _ (by rw [g.lenR];omega),g.lenL,g.lenR,Nat.sub_sub_self hj]

namespace Frame
variable (p : Frame g x y q w)
include p

theorem strand_newton (z : ℚ) (hp : 0 < j) (hj : j ≤ m) :
    layer (bracket l h (fun x => strand k z x ^ j)) w =
      ((-1:R)^(j+1)*j) * ((C (amplitude g w) * (C (scalar z)-X)^(m-1)).coeff (m-j)) := by
  have hv : ∀ z' ∈ l+h, Agree 1 (strand k z z') 0 := by
    intro y hy
    rw [strand_eq]
    exact (base_lead (x:=y) (by rw [g.maximal _ hy];have := g.short;omega)
      (z-1)).low.mono g.positive
  have he (i) (hi : i ≤ m) : Agree w (sel (strand k z) l i) (sel (strand k z) h i) := by
    rw [← agree_sub,chord_sel g z hi]
    exact p.chord_low z _
  have hh (i) : Agree w (bracket l h (fun s => strand k z s^i)) 0 := by
    rw [strand_eq]
    exact shifted_powers g g.basic p.base_cost (g.base_support _) _
  have ht := first_newton p.toMatching hp hj hv he hh
  rw [ht w (by omega),chord_sel g z hj,← p.lead,focus_coeff]
  have hz : Pure 0 ((-1:R)^(j+1)*j) := by simp [Pure]
  exact layer_zero_mul hz _ _

theorem power_leading (hp : 0 < j) (hj : j ≤ m) :
    ∃ A : R, ∀ z : ℚ, layer (bracket l h (fun t => strand k z t^j)) w =
        A * scalar z^(j-1) := by
  refine ⟨((-1:R)^(j+1)*j) * amplitude g w * (-1)^(m-j) * ((m-1).choose (m-j):R),?_⟩
  intro z
  rw [p.strand_newton z hp hj,coeff_C_mul,
    show C (scalar z)-X=C (-1)*X+C (scalar z) by rw [map_neg,map_one];ring,
    affine_power _ _ (by omega),show m-1-(m-j)=j-1 by omega]
  ring

theorem mixed_edge (hr : 2 ≤ r) (hi : r+i ≤ m) :
    layer (bracket l h (fun t => label k t^i*rem k t^r)) w = 0 := by
  obtain ⟨A,hA⟩ := p.power_leading (j:=r+i) (by omega) hi
  let H := bracket l h (fun t => (C (label k t)*X + C (rem k t))^(r+i))
  have he : Pairing.focus w H = C A*X^(r+i-1) := by
    apply scalar_ext
    intro z
    rw [focus_eval _ _ (pure_scalar z),eval_mul,eval_C,eval_pow,eval_X,← hA]
    unfold H
    rw [bracket_eval]
    simp only [strand,eval_pow,eval_add,eval_mul,eval_C,eval_X,mul_comm _ (scalar z),add_comm]
  have hh := congrArg (fun P : R[X] => P.coeff i) he
  change (Pairing.focus w H).coeff i = _ at hh
  rw [focus_coeff,coeff_C_mul_X_pow,ite_eq_right (by omega)] at hh
  rw [show H = _ from rfl,bracket_coeff] at hh
  simp only [affine_power _ _ (show i ≤ r+i by omega),Nat.add_sub_cancel] at hh
  let n := (r+i).choose i
  have ev : ∀ t, label k t ^ i * rem k t ^ r * (n:R) =
      n • (label k t^i*rem k t^r) := by intro t;rw [nsmul_eq_mul,mul_comm]
  change layer (bracket l h (fun t => label k t ^ i*rem k t ^ r*(n:R))) w=0 at hh
  simp only [ev,bracket,Multiset.sum_map_nsmul,← smul_sub] at hh
  rw [nsmul_eq_mul,layer_zero_mul (show Pure 0 (n:R) from by simp [Pure])] at hh
  have hn : n ≠ 0 := (Nat.choose_pos (show i ≤ r+i by omega)).ne'
  exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr hn)

theorem through (hi : n+k*i ≤ w) (hr : 2 ≤ r) (hm : r+i ≤ m) :
    ∑ t, label k (x t)^i * (layer (rem k (y t)^r) n-layer (rem k (x t)^r) n) = 0 := by
  rcases hi.eq_or_lt with hi|hi
  · have hh := p.mixed_edge hr hm
    rw [← hi,bracket,Path.layer_sub,strip,strip,list_sum p.left,list_sum p.right] at hh
    have he (z) : layer (label k z^i * rem k z^r) (n+k*i) =
        label k z^i * layer (rem k z^r) n := by
      rw [mul_comm,Path.layer_product_pure _ (pure_pow (show Pure k (label k z) from layer_pure ..) i),
        ite_eq_left (by omega),Nat.add_sub_cancel,mul_comm]
    simp only [he] at hh
    simp only [p.same] at hh
    simp only [mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr (sub_eq_zero.mp hh).symm
  exact p.moment hi _

theorem mean (hn : n ≤ 2*k) : Span (pts k x) 1 (sumRow k x y n) := by
  apply p.solve hn
  intro i hi r hr
  apply p.through _ le_rfl (by omega)
  have := Nat.mul_le_mul_left k (show r+2 ≤ m-1 by omega)
  rw [Nat.mul_add,mul_comm k (m-1)] at this
  have := p.order
  omega

end Frame

end StanleyM3.Gamma
