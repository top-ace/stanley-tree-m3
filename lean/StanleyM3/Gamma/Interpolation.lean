module
public import StanleyM3.Gamma.BasicMoments
public import StanleyM3.Moments.Labels
@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open Moments (alpha)
variable {K : Type} [Field K] {θ : Fin m → K}

/-- Values of a polynomial of degree at most d on the ordered nodes. -/
def Span (θ : Fin m → K) (d : ℕ) (v : Fin m → K) :=
  ∃ P : K[X], P.natDegree ≤ d ∧ ∀ i, P.eval (θ i) = v i

namespace Span
variable {u v : Fin m → K}

theorem constant (θ : Fin m → K) (c : K) (d : ℕ) : Span θ d (fun _ => c) :=
  ⟨C c,by simp,fun _ => eval_C⟩

theorem pure (θ : Fin m → K) (d : ℕ) : Span θ d (fun i => θ i^d) :=
  ⟨X^d,by simp,fun _ => by rw [eval_pow,eval_X]⟩

theorem add (h : Span θ d u) (g : Span θ d v) : Span θ d (fun i => u i + v i) := by
  obtain ⟨P,hp,h⟩ := h
  obtain ⟨Q,hq,g⟩ := g
  exact ⟨P+Q,natDegree_add_le_of_degree_le hp hq,fun i => by rw [eval_add,h,g]⟩

theorem sub (h : Span θ d u) (g : Span θ d v) : Span θ d (fun i => u i - v i) := by
  obtain ⟨P,hp,h⟩ := h
  obtain ⟨Q,hq,g⟩ := g
  exact ⟨P-Q,(natDegree_sub_le ..).trans (max_le hp hq),fun i => by rw [eval_sub,h,g]⟩

theorem mul (h : Span θ d u) (g : Span θ e v) : Span θ (d+e) (fun i => u i * v i) := by
  obtain ⟨P,hp,h⟩ := h
  obtain ⟨Q,hq,g⟩ := g
  exact ⟨P*Q,natDegree_mul_le.trans (Nat.add_le_add hp hq),fun i => by rw [eval_mul,h,g]⟩

theorem scale (h : Span θ d u) (c : K) : Span θ d (fun i => c * u i) :=
  (zero_add d : 0+d=d) ▸ ((constant θ c 0).mul h)

theorem sum {ι : Type} {T : Finset ι} {f : ι → Fin m → K}
    (h : ∀ i ∈ T, Span θ d (f i)) : Span θ d (fun j => ∑ i ∈ T, f i j) := by
  induction T using Finset.induction_on with
  | empty => simpa using constant θ 0 d
  | @insert x T hx ih =>
    simp only [sum_insert hx]
    exact (h x (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem affine (h : Span θ 1 u) : ∃ a b : K, ∀ i, u i = a+b*θ i := by
  obtain ⟨P,hP,h⟩ := h
  refine ⟨P.coeff 0,P.coeff 1,fun i => ?_⟩
  rw [← h i,eval_eq_sum_range' (n:=2) (by omega)]
  simp [Finset.sum_range_succ]

theorem linear {c b : K} (h : ∀ i, u i = c+b*θ i) : Span θ 1 u :=
  ⟨C c+C b*X,natDegree_add_le_of_degree_le (by simp)
      (natDegree_mul_le.trans (by simp)),fun i => by rw [h,eval_add,eval_mul,eval_X,eval_C,eval_C]⟩

theorem orthogonal (h : Span θ d u) (hθ : Function.Injective θ) (hn : n+d+1 < m) :
    ∑ i, alpha θ i * u i * θ i^n = 0 := by
  obtain ⟨P,hP,h⟩ := h
  apply Eq.trans _ (Moments.weighted_low hθ
    (P:=P*X^n) (by have hh := @natDegree_mul_le K _ P (X^n);rw [natDegree_X_pow] at hh;omega))
  exact Finset.sum_congr rfl fun i _ => by rw [eval_mul,eval_pow,eval_X,h,mul_assoc]

end Span

def pts (k : ℕ) (x : Fin m → RTree) (i : Fin m) := emb (label k (x i))

def entry (n : ℕ) (F : R) := emb (layer F n)
def remRow (k n : ℕ) (x : Fin m → RTree) (i : Fin m) := entry n (rem k (x i))

namespace Frame
variable (f : Frame g x y q w)
include f

theorem distinct : Function.Injective (pts k x) :=
  fun _ _ h => f.unique (emb_injective h)

theorem proportional (hn : n < q+k) :
    ∃ c : Fr, ∀ i, remRow k n y i-remRow k n x i = alpha (pts k x) i*c := by
  let v := fun i => remRow k n y i-remRow k n x i
  have hh (i : ℕ) (hi : i+0+1 < m) : ∑ t, v t * pts k x t ^ i = 0 := by
    have h := Nat.mul_le_mul_left k (show i+1 ≤ m-1 by omega)
    rw [Nat.mul_succ,mul_comm k (m-1)] at h
    have hv := congrArg emb (f.moment (n:=n) (i:=i) (by have := f.order;omega) 1)
    simp only [pow_one,map_sum,map_mul,map_pow,map_sub,map_zero] at hv
    simpa only [v,pts,remRow,entry,mul_comm] using hv
  obtain ⟨P,hP,hv⟩ := (Moments.low_moments_iff (d:=0) f.distinct v).mp hh
  refine ⟨P.coeff 0,fun i => (hv i).trans ?_⟩
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP),eval_C,coeff_C_zero]

theorem diagonal_ne (i : Fin m) : remRow k q y i-remRow k q x i ≠ 0 := by
  rw [remRow,remRow,entry,entry,← map_sub,← Path.layer_sub]
  exact emb_ne (f.first_difference i).2

theorem principal : ∃ c : Fr, c ≠ 0 ∧
    ∀ i, remRow k q y i-remRow k q x i = alpha (pts k x) i*c := by
  obtain ⟨c,hc⟩ := f.proportional (n:=q) (by have := g.positive;omega)
  let i : Fin m := ⟨0,by have := g.three;omega⟩
  exact ⟨c,fun he => f.diagonal_ne i (by rw [hc,he,mul_zero]),hc⟩

end Frame

end StanleyM3.Gamma
