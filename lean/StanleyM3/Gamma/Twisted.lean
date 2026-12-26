module
public import StanleyM3.Gamma.MomentEdge

@[expose] public section
noncomputable section
namespace StanleyM3.Gamma
open RTree Polynomial M3 Pairing Shared Finset
open scoped Classical
variable {a b c n m i j k d e r s q w N L : ℕ} {l h u v : Multiset RTree}
variable {F G A B : R} {x y : Fin m → RTree} {g : Data a m s k l h u}

open Moments (alpha)
variable {K : Type} [Field K] {t U V : Fin m → K}

def Twisted (t : Fin m → K) (d : ℕ) (U : Fin m → K) :=
  ∃ P, Span t d P ∧ ∀ i, U i = alpha t i * P i

theorem Twisted.zero (t : Fin m → K) (d : ℕ) : Twisted t d (fun _ => 0) :=
  ⟨_,Span.constant t 0 d,fun _ => (mul_zero _).symm⟩

theorem Twisted.prop (hv : ∃ c, ∀ i, U i=alpha t i*c) : Twisted t 0 U := by
  obtain ⟨c,hc⟩ := hv
  exact ⟨_,Span.constant t c 0,hc⟩

theorem Twisted.add (h : Twisted t d U) (g : Twisted t d V) :
    Twisted t d (fun i => U i+V i) := by
  obtain ⟨P,hP,h⟩ := h
  obtain ⟨Q,hQ,g⟩ := g
  exact ⟨_,hP.add hQ,fun i => by dsimp only; rw [h,g,mul_add]⟩

theorem Twisted.scale (h : Twisted t d U) (c : K) :
    Twisted t d (fun i => c*U i) := by
  obtain ⟨P,hP,h⟩ := h
  exact ⟨_,hP.scale c,fun i => by dsimp only; rw [h,mul_left_comm]⟩

theorem Twisted.mul (h : Twisted t d U) (g : Span t e V) :
    Twisted t (d+e) (fun i => U i*V i) := by
  obtain ⟨P,hP,h⟩ := h
  exact ⟨_,hP.mul g,fun i => by dsimp only; rw [h,mul_assoc]⟩

theorem Span.twist (h : Span t d U) (g : Twisted t e V) :
    Twisted t (d+e) (fun i => U i*V i) := by
  rw [add_comm,show (fun i => U i*V i)=(fun i => V i*U i) from funext fun _ => mul_comm ..]
  exact g.mul h

theorem Twisted.square (h : Twisted t d U) (g : Twisted t e V)
    (ht : Span t 2 (fun i => (alpha t i)^2)) :
    Span t (2+(d+e)) (fun i => U i*V i) := by
  obtain ⟨P,hP,h⟩ := h
  obtain ⟨Q,hQ,g⟩ := g
  have he : (fun i => U i*V i)=(fun i => (alpha t i)^2*(P i*Q i)) := by
    funext i;rw [h,g];ring
  rw [he];exact ht.mul (hP.mul hQ)

theorem Twisted.sum {ι : Type} {S : Finset ι} {f : ι → Fin m → K}
    (h : ∀ i ∈ S, Twisted t d (f i)) : Twisted t d (fun j => ∑ i ∈ S, f i j) := by
  induction S using Finset.induction_on with
  | empty => simpa using zero t d
  | @insert x S hx ih =>
    simp only [sum_insert hx]
    exact (h x (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem Twisted.cancel (h : Twisted t d U) (ht : Function.Injective t)
    (hr : r+d+1 < m) : ∑ i, t i^r * U i = 0 := by
  obtain ⟨P,hP,h⟩ := h
  refine Eq.trans (sum_congr rfl ?_) (hP.orthogonal ht hr)
  intro i _
  rw [h,mul_comm]

def entries (f : Fin m → R) (n : ℕ) (i : Fin m) := entry n (f i)

theorem entry_zero (h : Agree n F 0) (hi : i < n) : entry i F = 0 := by
  rw [entry,layers_agree h hi,map_zero]

theorem coeff_span_mul {t : Fin m → Fr} {A B : Fin m → R}
    (h : ∀ i j, i+j=n → Span t d (entries A i) ∨ ∀ v, entries B j v = 0)
    (h' : ∀ i j, i+j=n → Span t e (entries B j) ∨ ∀ v, entries A i v = 0) :
    Span t (d+e) (entries (fun v => A v*B v) n) := by
  unfold entries
  simp only [entry_mul]
  apply Span.sum
  rintro ⟨i,j⟩ hij
  have he : i+j=n := mem_antidiagonal.mp hij
  change Span t _ (fun v => entries A i v*entries B j v)
  rcases h i j he with h|h
  · rcases h' i j he with h'|h'
    · exact h.mul h'
    simp only [h',zero_mul];exact Span.constant ..
  simp only [h,mul_zero];exact Span.constant ..

end StanleyM3.Gamma
