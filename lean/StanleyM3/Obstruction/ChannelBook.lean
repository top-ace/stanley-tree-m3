module
public import StanleyM3.Obstruction.Channel
public import StanleyM3.Obstruction.TwoDegrees

/-! Passing the actual root equation to a coefficient after fixing all
marks other than P,U and putting P=1, v=βU. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset
open MvPolynomial (pderiv)
open scoped Polynomial.Bivariate
variable {w : Window} {W : ℕ} {K : Type*} [Field K] {S H : K[X]}

theorem Book.empty (w : Window) (W : ℕ) : Book w W (0:K[X]) 0 := by
  constructor
  · exact fun _ => ⟨0,by simp,by simp⟩
  intro _
  refine ⟨fun _ _ => 0,fun _ _ _ _ h => (h rfl).elim,?_,?_⟩
  · simp [collected,piece,term]
  simp [collectedDx,pieceDx,termDx]

theorem Book.scale (h : Book w W S H) (a : K) : Book w W (C a * S) (C a * H) := by
  constructor
  · intro hw
    obtain ⟨c,hc,hc'⟩ := h.low hw
    refine ⟨a*c,?_,?_⟩
    · rw [hc,map_mul,mul_assoc]
    rw [hc',map_mul]
    ring
  intro hw
  obtain ⟨A,hA,hS,hH⟩ := h.high hw
  refine ⟨fun d i => a * A d i,fun d hd i hi hh => hA _ hd _ hi (right_ne_zero_of_mul hh),?_,?_⟩
  · simp only [hS,collected,piece,term,mul_sum,map_mul,mul_assoc]
  simp only [hH,collectedDx,pieceDx,termDx,mul_sum,map_mul,mul_assoc]

variable {c : ℕ → ℕ} {m j t : ℕ} {ν : Exp} {β : ℚ} {T : R}

def original (w : Window) (ν : Exp) (m j : ℕ) := orig ν + w.k*m + (w.r-w.k)*j

theorem original_tag (w : Window) (ν : Exp) (hj : j ≤ m) :
    original w ν m j = orig (tag w.k w.r ν (m-j) j) := by
  unfold original
  rw [tag,map_add,map_add,orig_single,orig_single,Nat.mul_sub,Nat.sub_mul]
  have := Nat.mul_le_mul_left w.k hj
  have := Nat.mul_le_mul_right j w.kr.le
  omega

theorem original_step (w : Window) (ν : Exp) (m j : ℕ) :
    original w ν m (j+1) = original w ν m j + (w.r-w.k) := by
  simp only [original,Nat.mul_succ,add_assoc]

structure Signal (w : Window) (c : ℕ → ℕ) (t : ℕ) (T : R) : Prop where
  grade : HasCost c t T
  unit : UnitCosts w c
  marks : MarkBound w (w.n+3) T
  weight : (wt T).natDegree ≤ w.a*(w.n+3)
  equation : ∃ F D, Equation w F T D

theorem Signal.of_book {a m s k r ε η l h u v c'}
    (q : M3.Comparison a m s c' l h u v) (b : M3.Book a m s k l h u v c t ε η)
    (hkr : k < r) (hra : r < a-k) (hk : c k = 1) (hr : c r = 1) :
    Signal (window q b hkr hra) c t (M3.part c t (M3.core l h)) := by
  have hm := q.three
  let w := window q b hkr hra
  have hl : l.card = w.n+3 := q.lenL.trans (Nat.sub_add_cancel hm).symm
  have hh : h.card = w.n+3 := q.lenR.trans (Nat.sub_add_cancel hm).symm
  obtain ⟨hx,hy⟩ := core_bounds (w := w) q.left q.right hl hh c t
  exact ⟨cost_part _ _ _,⟨b.free.x,b.free.z,hk,hr⟩,hx,hy,_,_,equation_of_book q b hkr hra⟩

theorem Signal.root (h : Signal w c t T) (hν : clean w ν) (hw : w.k*(w.n+2) < orig ν)
    (hs : ((rootMap w T).coeff ν).natDegree ≤ w.n+2) :
    Book w (orig ν) ((rootMap w T).coeff ν) ((rootMap w (pderiv w.a T)).coeff ν) := by
  obtain ⟨_,_,he⟩ := h.equation
  exact he.root_book hν h.marks h.weight hw hs

theorem Signal.book (h : Signal w c t T) (hν : eligible w ν)
    (hm : Finsupp.weight c ν + m = t) (hβ : β ≠ 0) (hw : w.k*(w.n+2) < original w ν m j)
    (hs : (((gather w β T).coeff ν).coeff j).natDegree ≤ w.n+2) :
    Book w (original w ν m j) (((gather w β T).coeff ν).coeff j)
      (((gather w β (pderiv w.a T)).coeff ν).coeff j) := by
  rw [h.unit.channel_coeff h.grade hν hm] at hs ⊢
  rw [h.unit.channel_coeff (h.grade.derivative h.unit.x) hν hm]
  by_cases hj : j ≤ m
  · rw [ite_eq_left hj,natDegree_C_mul (pow_ne_zero _ (inv_ne_zero hβ))] at hs
    rw [original_tag w ν hj] at hw ⊢
    rw [ite_eq_left hj,ite_eq_left hj]
    exact (h.root (hν.clean_tag _ _) hw hs).scale _
  rw [ite_eq_right hj,ite_eq_right hj]
  exact Book.empty _ _

end StanleyM3.Obstruction
