module
public import StanleyM3.Many.Chart

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
open RTree M3
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
variable {F G : R} {τ : ℕ → ℚ} {σ : ℕ → T} {t : RTree}
variable {s L j : ℕ} {x y : Fin m → RTree} {l h v v' : Multiset RTree}

def atLine (A A' E B B' : Fin m → T) (i : Fin m) (z v : T) :=
  ∏ j, (A i-A' j+z*(E i-E j)+v*(B i-B' j))

def lineAt (τ : ℕ → ℚ) (r b : ℕ) (x y : Fin m → RTree) :=
  atLine (Arow τ x) (Arow τ y) (Erow τ r x) (Erow τ b x) (Erow τ b y)

def fullAt (τ : ℕ → ℚ) (r b : ℕ) (x y : Fin m → RTree) :=
  spread (Arow τ x) (Arow τ y) (Erow τ r x) (Erow τ b x) (Erow τ b y)

variable (q : Chart a m s r b l h v x y)
include q

theorem Chart.scaled_root (τ : ℕ → ℚ) (c : ℚ) (w z v' : T) (i : Fin m) :
    assess (perturb (fun i => C (c^i)*base τ i) a r b w (dilate c z) (dilate c v'))
      (subst a (-tailQ (x i)) (core l h)) =
      -((-1)^m * dilate c (lineAt τ r b x y i z v')) := by
  rw [q.at_root,lineAt,atLine,map_prod,show (-1:T)^m=∏ _ : Fin m,(-1:T) by simp,
    ← prod_mul_distrib]
  refine congrArg Neg.neg (prod_congr rfl fun j _ => ?_)
  rw [q.toMarks.form (q.right_order j),q.toMarks.form (q.left_order i),q.same j]
  simp only [dilate_base,map_add,map_mul,map_sub,Arow,Erow]
  ring

theorem Chart.strip_lift (τ : ℕ → ℚ) (w z v' : T) (i : Fin m)
    (h : ∀ c : ℚ, ∃ Z V, dilate c Z=C (c^r)*z ∧ dilate c V=C (c^b)*v' ∧
      Van n (lineAt τ r b x y i Z V)) : Van n (fullAt τ r b x y w z v') := by
  rw [fullAt,← q.eval]
  have hx : x i ∈ l := by rw [← q.alignL];exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ i))
  apply recover q.toPair hx
  intro c
  obtain ⟨Z,V,hz,hv,hh⟩ := h c
  rw [perturb_dilated,← hz,← hv,q.scaled_root]
  exact ((hh.dilate c).left _).opp

theorem Chart.two (τ : ℕ → ℚ) (i : Fin m) (hc : c≤r) (hg : g≤b)
    (h : ∀ z v, Van n (lineAt τ r b x y i (X^c*z) (X^g*v)))
    (w z v' : T) : Van n (fullAt τ r b x y w (X^c*z) (X^g*v')) := by
  apply q.strip_lift τ _ _ _ i
  intro t
  have := q.high
  have := q.small
  obtain ⟨Z,hz⟩ := dilate_find t hc (by omega) z
  obtain ⟨V,hv⟩ := dilate_find t hg (by omega) v'
  exact ⟨_,_,hz,hv,h _ _⟩

theorem Chart.one (τ : ℕ → ℚ) (i : Fin m) (hc : c≤r)
    (h : ∀ z, Van n (lineAt τ r b x y i (X^c*z) 0))
    (w z : T) : Van n (fullAt τ r b x y w (X^c*z) 0) := by
  apply q.strip_lift τ _ _ _ i
  intro t
  have := q.small
  obtain ⟨Z,hz⟩ := dilate_find t hc (by omega) z
  exact ⟨_,0,hz,by simp,h _⟩

theorem Chart.strip (τ : ℕ → ℚ) (hd : d ≤ b) :
    Strip d (Arow τ x) (Arow τ y) (Erow τ r x) (Erow τ b x) (Erow τ b y) := by
  intro i g n hg hh w z v'
  have := q.small
  have hv := q.two (n:=n) τ i (by omega : 1≤r) (by omega : g+1≤b)
  simp only [pow_one] at hv
  exact hv hh w z v'

end StanleyM3.Many
