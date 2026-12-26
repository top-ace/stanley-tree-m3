module
public import StanleyM3.Obstruction.BookInterval
public import StanleyM3.M3.Bookkeeping

/-! The homogeneous bookkeeping window attached to the two candidate
forests. It is constructed using the actual smaller forest on each side. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial RTree
open M3 (Comparison part focus core minor Free Common)
open scoped Classical
variable {a m s c k r t ε η : ℕ} {l h u v : Multiset RTree} {d : ℕ → ℕ}

theorem kept_total_le (q : Comparison a m s c l h u v) :
    total (M3.kept u v) ≤ s := by
  rw [M3.kept]
  split
  · simp
  exact q.totL.le

def window (q : Comparison a m s c l h u v) (b : M3.Book a m s k l h u v d t ε η)
    (hkr : k < r) (hra : r < a-k) : Window where
  a := a
  n := m-3
  k := k
  r := r
  s := s
  s₀ := total (M3.kept u v)
  ε := decide (ε ≠ 0)
  η := decide (η ≠ 0)
  pos := b.free.pos
  kr := hkr
  ra := hra
  sa := q.small_lt.trans q.smaller
  s₀s := kept_total_le q
  extra he := (b.extra (of_decide_eq_true he)).2

theorem factor_origin (w : Window) {e : ℕ} (he : e ≤ 1) :
    factor w (decide (e ≠ 0)) = M3.origin w.a w.k e := by
  rcases show e = 0 ∨ e = 1 by omega with rfl|rfl <;> simp [factor,M3.origin]

theorem equation_of_book (q : Comparison a m s c l h u v)
    (b : M3.Book a m s k l h u v d t ε η)
    (hkr : k < r) (hra : r < a-k) :
    Equation (window q b hkr hra) (part d t (focus l h u v))
      (part d t (core l h)) (part d t (minor u v)) := by
  let w := window q b hkr hra
  have hm := q.three
  refine ⟨?_,?_,?_,b.small_degree⟩
  · change _ = _ * factor w (decide (η ≠ 0)) + _ * (p a + factor w (decide (ε ≠ 0)))^(m-3+3)
    rw [Nat.sub_add_cancel hm,factor_origin w b.eta,factor_origin w b.eps,mul_comm]
    exact b.equation
  · change M3.Agree (a*(m-3+2)+s+1) _ _
    rw [Nat.mul_comm,show m-3+2 = m-1 by omega]
    exact b.lower
  change _ ≤ a*(m-3+3)+total (M3.kept u v)
  rw [Nat.sub_add_cancel hm,Nat.mul_comm]
  exact b.upper

theorem exists_window (q : Comparison a m s c l h u v)
    (hd : Free a k d) (hc : Common (l+h) (fun x => Path.number x (a-k)))
    (hkr : k < r) (hra : r < a-k) :
    ∃ t ε η, ∃ b : M3.Book a m s k l h u v d t ε η,
      Equation (window q b hkr hra) (part d t (focus l h u v))
        (part d t (core l h)) (part d t (minor u v)) := by
  obtain ⟨t,ε,η,b⟩ := q.book hd hc
  exact ⟨t,ε,η,b,equation_of_book q b hkr hra⟩

end StanleyM3.Obstruction
