module
public import StanleyM3.Obstruction.ForcedData
public import StanleyM3.HighCol.Packing

/-! A hypothetical noncommon single-edge table, including the paired
enumeration obtained at the least and greatest varying indices. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
open M3 (Comparison Free tailQ cost part)
open HighCol (Paired Endpoints counts)
open scoped Classical

abbrev sc (u : ℚ) : R := MvPolynomial.C u

structure Candidates where
  a : ℕ
  m : ℕ
  s : ℕ
  c : ℕ
  k : ℕ
  r : ℕ
  l : Multiset RTree
  h : Multiset RTree
  u : Multiset RTree
  v : Multiset RTree
  x : Fin m → RTree
  y : Fin m → RTree
  cmp : Comparison a m s c l h u v
  limits : Endpoints a k r (l+h)
  paired : Paired k l h x y

namespace Candidates
variable (g : Candidates)

abbrev b : Fin g.m → ℚ := counts g.x g.k
abbrev leftLast : Fin g.m → ℚ := counts g.x g.r
abbrev rightLast : Fin g.m → ℚ := counts g.y g.r
abbrev z := g.a-g.k
abbrev n := g.m-3
abbrev B := g.l+g.h

theorem three : 3 ≤ g.m := g.cmp.three
theorem n_add : g.n+3 = g.m := Nat.sub_add_cancel g.three
theorem nk : 0 < g.k := g.limits.pos
theorem kr : g.k < g.r := g.limits.distinct
theorem rz : g.r < g.z := g.limits.last
theorem za : g.z < g.a := Nat.sub_lt g.cmp.pos g.nk
theorem half : 2*g.r < g.a := g.limits.half_last g.cmp
theorem khalf : 2*g.k < g.a := g.limits.half
theorem bound_k : (g.m-1)*g.k < g.a := g.paired.k_bound g.cmp.toPair
theorem b_inj : Function.Injective g.b := g.paired.counts_injective

theorem left (i : Fin g.m) : g.x i ∈ g.B := Multiset.mem_add.mpr (.inl (g.paired.mem_left i))
theorem right (i : Fin g.m) : g.y i ∈ g.B := Multiset.mem_add.mpr (.inr (g.paired.mem_right i))
theorem left_size (i : Fin g.m) : (g.x i).order = g.a := g.cmp.maximal _ (g.left i)
theorem right_size (i : Fin g.m) : (g.y i).order = g.a := g.cmp.maximal _ (g.right i)
theorem left_label (i : Fin g.m) : (Path.number (g.x i) g.k : ℚ) = g.b i := rfl
theorem right_label (i : Fin g.m) : (Path.number (g.y i) g.k : ℚ) = g.b i :=
  congrFun g.paired.counts_eq.symm i

/-- The three cost assignments used in the last-column and forced-term proofs. -/
def price (main outside large : ℕ) (i : ℕ) : ℕ :=
  if i = g.a ∨ i = g.z then 0 else
  if i = g.k ∨ i = g.r then main else if g.r < i then large else outside

def finalCost := g.price 1 3 3
def probeCost := g.price 4 8 3
def lastCost := g.price 1 3 1

theorem price_free {t l h : ℕ} (ht : 0 < t) (hl : 0 < l) (hh : 0 < h) :
    Free g.a g.k (g.price t l h) := by
  refine ⟨g.nk,g.khalf,by simp [price],by simp [price,z],?_⟩
  intro i hi hz
  unfold price z
  split_ifs <;> grind

theorem price_k (t l h : ℕ) : g.price t l h g.k = t := by
  have := g.kr
  have := g.rz
  have := g.za
  simp [price,show g.k ≠ g.a by omega,show g.k ≠ g.z by omega]

theorem price_r (t l h : ℕ) : g.price t l h g.r = t := by
  have := g.rz
  have := g.za
  simp [price,show g.r ≠ g.a by omega,show g.r ≠ g.z by omega]

theorem final_free : Free g.a g.k g.finalCost := g.price_free (by decide) (by decide) (by decide)
theorem probe_free : Free g.a g.k g.probeCost := g.price_free (by decide) (by decide) (by decide)
theorem last_free : Free g.a g.k g.lastCost := g.price_free (by decide) (by decide) (by decide)

structure Run (d : ℕ → ℕ) where
  t : ℕ
  eps : ℕ
  eta : ℕ
  book : M3.Book g.a g.m g.s g.k g.l g.h g.u g.v d t eps eta

theorem run {d : ℕ → ℕ} (hd : Free g.a g.k d) : Nonempty (g.Run d) := by
  obtain ⟨t,ε,η,h⟩ := g.cmp.book hd g.limits.complement
  exact ⟨⟨t,ε,η,h⟩⟩

end Candidates

namespace Candidates.Run
variable {g : Candidates} {d : ℕ → ℕ} (u : g.Run d)

def w : Window := window g.cmp u.book g.kr g.rz

abbrev output : R := part d u.t (M3.core g.l g.h)
def atRoot : R →ₐ[ℚ] R := subst g.a (-M3.origin g.a g.k u.eps)

theorem factor_eq : factor u.w u.w.ε = M3.origin g.a g.k u.eps :=
  factor_origin u.w u.book.eps

theorem signal (hk : d g.k = 1) (hr : d g.r = 1) : Signal u.w d u.t u.output :=
  Signal.of_book g.cmp u.book g.kr g.rz hk hr

theorem first_weight : u.w.n + 3 = g.m := g.n_add

theorem packing {A β : ℚ}
    (he : ∀ i, g.leftLast i = A + β * g.b i ∧ g.rightLast i = A + β * g.b i) :
    Packing u.w := by
  obtain ⟨_,ht,hi⟩ := g.limits.affine_bound g.paired g.cmp.toPair he
  have hm := g.three
  constructor
  · change g.r * (g.m-3+2) < g.a
    rwa [Nat.mul_comm,show g.m-3+2=g.m-1 by omega]
  intro hε
  change decide (u.eps ≠ 0) = true at hε
  change g.r * (g.m-3+2) < g.a-g.k
  rw [Nat.mul_comm,show g.m-3+2=g.m-1 by omega]
  apply hi
  intro i
  rw [u.book.counts _ (g.left i)]
  have := u.book.eps
  have := of_decide_eq_true hε
  omega

end Candidates.Run
end StanleyM3.Obstruction
