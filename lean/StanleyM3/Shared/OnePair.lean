module
public import StanleyM3.Shared.BundleBounds

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical
variable {K : Type} [Field K] [CharZero K] {φ : Z →+* K} {z : Z} {g : Data a m s k l h u}

namespace Initial
variable (w : Initial g φ z n j)
include w

theorem no_two_doubles (hj : j=1) (ht : (g.colors φ).card=2) (hm : m=4) : False := by
  have hv := w.double_lower hj hm
  have hz := w.vanished (show 3 ≤ m by omega) (fun b hb => by
    rw [show m-3=1 by omega]
    exact w.no_simple_poles w.start_segment hv.le hb)
  obtain ⟨r,hr,hh,_,he⟩ := w.two
  have hle := w.width hh
  have he' : r=0 := by
    by_contra hn
    have er : r=1 := by omega
    have e := congrArg (fun P : K[X] => P.coeff j) hz
    simp only [dilate_entry,coeff_zero] at e
    change (taylor (-1) (g.leading φ n j)*X^j).coeff 3 = 0 at e
    rw [he,taylor_mul,map_add,taylor_one,taylor_X,map_neg (C : K →+* K[X]),
      map_one (C : K →+* K[X]),show (1:K[X])+(X+-1)=X by ring,
      taylor_mul,taylor_C,taylor_X_pow,er,show X^j=(X:K[X]) by rw [hj,pow_one],
      pow_one,coeff_mul_X,coeff_X_mul,coeff_C_mul,coeff_add,coeff_X_one,coeff_C,
      ite_eq_right (by decide),add_zero,mul_one] at e
    exact hr (er.symm ▸ e)
  have hl := bound hr g.window
  rw [he',add_zero,hm,hj,one_mul,one_mul] at hl
  obtain ⟨b,hb,hn⟩ := w.sharp
  have hu := w.limit w.start_segment hb
  rw [w.double_count hj ht hm hb] at hu
  norm_num at hl
  have := g.short
  omega

theorem one_pair : j+2=m ∧ (g.colors φ).card+1=m :=
  w.cases.resolve_right fun h => w.no_two_doubles h.1 h.2.1 h.2.2

theorem singleton : ∃ b ∈ g.colors φ, g.count φ b = 1 := by
  by_contra! h
  have hh : ∑ _b ∈ g.colors φ, 2 ≤ ∑ b ∈ g.colors φ, g.count φ b :=
    Finset.sum_le_sum (fun b hb => by have := h b hb;have := g.count_pos φ hb;omega)
  rw [Finset.sum_const,smul_eq_mul,g.count_total] at hh
  have := w.one_pair
  have := w.many
  omega

theorem single_upper (sg : Segment g d) : n < a-d := by
  obtain ⟨b,hb,he⟩ := w.singleton
  have ht := w.limit sg hb
  rw [he,one_mul] at ht
  have := sg.half
  omega

theorem four : 4 ≤ m := by
  have hm := g.three
  have hj := w.one_pair.1
  have ht := w.single_lower hj g.window
  have hu := w.single_upper w.start_segment
  by_contra! h
  rw [show j=1 by omega,one_mul] at ht
  omega

theorem endpoint : ¬ Segment g ((m-2)*k) := by
  intro sg
  have hj := w.one_pair.1
  have ht := w.single_lower hj g.window
  have hu := w.single_upper sg
  rw [show m-2=j by omega] at hu
  omega

theorem shape : ∃ c : K, c ≠ 0 ∧ g.leading φ n j = (1+X)*C c := by
  obtain ⟨r,hr,hh,_,he⟩ := w.two
  have := w.width hh
  have := w.one_pair.1
  simp only [show r=0 by omega,pow_zero,mul_one] at he hr
  exact ⟨_,hr,he⟩

end Initial

end StanleyM3.Shared
