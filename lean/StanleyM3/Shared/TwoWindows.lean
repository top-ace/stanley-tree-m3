module
public import StanleyM3.Shared.CommonFactor

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree Finset
open scoped Classical
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}
variable {g : Data a m s k l h u}

open StanleyM3.Path

def clearMarks (a k : ℕ) : Z →+* Z :=
  MvPolynomial.eval₂Hom (MvPolynomial.C : ℤ →+* Z)
    (fun i => if i=a ∨ i=a-k then 0 else MvPolynomial.X i)

def clearR (a k : ℕ) : R →ₐ[ℚ] R :=
  MvPolynomial.aeval (fun i => if i=a ∨ i=a-k then 0 else p i)

theorem clear_embed (a k : ℕ) (z : Z) :
    embed (clearMarks a k z) = clearR a k (embed z) := by
  induction z using MvPolynomial.induction_on with
  | C c =>
    simp [embed,clearMarks,clearR]
  | add z w hz hw => rw [map_add,map_add,hz,hw,map_add,map_add]
  | mul_X z i hz =>
    rw [map_mul,map_mul,hz,map_mul,map_mul]
    simp only [embed,clearMarks,clearR,MvPolynomial.eval₂Hom_X',MvPolynomial.map_X,
      MvPolynomial.aeval_X]
    split <;> simp [p]

theorem Data.beta_low (g : Data a m s k l h u) (hx : x∈l+h) :
    (wt (embed (g.beta x))).natDegree ≤ k := by
  by_cases he : g.beta x=0
  · simp [he]
  have hn : wt (embed g.G) * wt (embed (g.beta x)) ≠ 0 := by
    refine mul_ne_zero ?_ ?_ <;> intro hw
    · exact g.nonzero (injective (by rw [← wt_one (embed g.G),hw,eval_zero,map_zero]))
    exact he (injective (by rw [← wt_one (embed (g.beta x)),hw,eval_zero,map_zero]))
  have hh := congrArg (fun z => wt (embed z)) (g.eqn x hx)
  simp only [map_mul,map_sub,embed_θ,Pairing.label] at hh
  refine (natDegree_le_of_dvd (dvd_mul_left _ _) hn).trans ?_
  rw [← hh,layer_pure,layer_pure,← sub_mul,← map_sub]
  exact (natDegree_C_mul_le ..).trans (by rw [natDegree_X_pow])

theorem Data.clear_beta (g : Data a m s k l h u) (hx : x∈l+h) :
    clearMarks a k (g.beta x)=g.beta x := by
  apply injective
  rw [clear_embed]
  refine below_of_degree (n:=a-k) ((g.beta_low hx).trans_lt (by have := g.short;omega)) _ ?_
  intro j hj
  rw [clearR,p,MvPolynomial.aeval_X,ite_eq_right (by omega)]
/-- Integer polynomial of equation (twowin). Only Q is specialized at
zero in the two freed marks. The beta labels are left untouched. -/
def Data.twoFree (g : Data a m s k l h u) :=
  sheet (atom (clearMarks a k)) g.beta l - sheet (atom (clearMarks a k)) g.beta h

theorem Data.twoFree_eq (g : Data a m s k l h u) :
    g.twoFree=grid (clearMarks a k) g.beta l h := by
  have hh (w : Multiset RTree) (hw : ∀ y ∈ w, y ∈ l+h) :
      sheet (atom (clearMarks a k)) g.beta w =
        sheet (atom (clearMarks a k)) (clearMarks a k ∘ g.beta) w := by
    unfold sheet
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun y hy => ?_)
    rw [Function.comp_apply,g.clear_beta (hw y hy)]
  rw [Data.twoFree,grid,hh l (fun _ hi => by simp [hi]),hh h (fun _ hi => by simp [hi])]

theorem Data.twowindows (g : Data a m s k l h u)
    (hb : b<k) (hp : Present g.base b)
    (he : e = if Present g.base k then k-b else 0)
    (hn : (((g.twoFree).coeff i).coeff j).coeff r ≠ 0) :
    (m-1)*a+s < i+(j+r)*a+j*e ∧ i+(j+r)*a ≤ m*a := by
  have hw : Window g e := by
    rw [he]
    split
    · simpa only [add_zero] using g.prior_window hb hp
        (b:=0) (fun _ h => by omega) (by omega)
    · rename_i h;exact g.missing h
  rw [g.twoFree_eq] at hn
  exact ⟨lt_of_not_ge (fun hi => hn (hw.low _ hi)),le_of_not_gt (fun hi => hn (grid_high _ g hi))⟩

end StanleyM3.Shared
