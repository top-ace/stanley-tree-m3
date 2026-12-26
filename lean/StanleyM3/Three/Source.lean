module
public import StanleyM3.Three.RawMatched
public import StanleyM3.Disjoint.Room

/-! A pair of rows is traced back to its last differing segment.
After the second disjoint record that segment occurs strictly after k. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open scoped Classical
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}


inductive Journey (q : Alpha a 3 s c k l h u v) : Record q → Prop
  | second {p : Record q} (old : Trail q true p) (later : k < p.b) (apart : p.disjoint) :
      Journey q p
  | step {p z : Record q} (old : Journey q p) (next : Step p z) : Journey q z

namespace Journey

theorem trail (w : Journey q p) : Trail q true p := by
  cases w with
  | second h _ _ => exact h
  | step _ h => exact h.trail

theorem later (w : Journey q p) : k < p.b := by
  cases w with
  | second _ h _ => exact h
  | step _ h => exact lt_of_le_of_lt (by exact Record.lower _) h.lt

end Journey

structure Source (p : Record q) (x y : RTree) (j d n : ℕ) (f : ℚ[X]) : Prop where
  late : k+d ≤ j
  upto : j ≤ p.b
  step : (j = p.b ∧ p.geo ≤ n) ∨ (j+p.d ≤ p.b ∧ p.d ≤ n)
  actual : Present x j
  changed : lastSeg j x ≠ lastSeg j y
  small : d ≤ k
  degree : n+2 ≤ d
  positive : 0 < n
  ne : f ≠ 0
  similar : ∀ i ≤ p.b, Similar n (route x i) (route y i)
  value : ∀ i ≤ p.b, Present x i →
    (pathProd x i).coeff n - (pathProd y i).coeff n = if j ≤ i then f else 0

theorem source_here (tr : Trail q true p) (hb : k < p.b)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hd : p.seg x ≠ p.seg y) :
    ∃ j d n f, Source p x y j d n f := by
  have hv := p.geo_diff hx hy hd
  rw [map_sub,X_pow_dvd_iff] at hv
  push Not at hv
  let n := Nat.find hv
  obtain ⟨hn,hne⟩ := Nat.find_spec hv
  change n < p.d-1 at hn
  let f := (p.Rseg x-p.Rseg y).coeff n
  have hl : Close n (p.Rseg x) (p.Rseg y) := X_pow_dvd_iff.mpr
    fun i hi => not_not.mp fun he => Nat.find_min hv hi ⟨hi.trans hn,he⟩
  have hg := p.geo_agree hx hy
  rw [map_sub] at hg
  have hn' : p.geo ≤ n := le_of_not_gt fun h => hne (X_pow_dvd_iff.mp hg _ h)
  have hd' := (tr.segment.resolve_left hb.ne').2
  refine ⟨p.b,p.d,n,f,hd',le_rfl,.inl ⟨rfl,hn'⟩,p.present hx,hd,tr.small,by omega,
    p.positive.trans_le hn',hne,?_,?_⟩
  · intro i hi
    rcases hi.eq_or_lt with e|e
    · rw [e,(p.segment_eq hx).1,(p.segment_eq hy).1]
      refine Similar.append ((tr.prior _ hx _ hy _ (p.cut _ hx).2.2.1).mono (by omega))
        (Similar.single ((p.order hx).trans (p.order hy).symm) hl)
    exact (tr.prior _ hx _ hy _ e).mono (by omega)
  intro i hi _
  rcases hi.eq_or_lt with e|e
  · have hh : Close p.d (pathProd x (p.b-p.d)) (pathProd y (p.b-p.d)) :=
      (tr.prior _ hx _ hy _ (p.cut _ hx).2.2.1).product
    rw [e,ite_eq_left le_rfl,p.current_path hx,p.current_path hy,
      (hh.mul_right (p.Rseg x)).coeff (by omega : n < p.d),← coeff_sub,← mul_sub,
      left_edge _ _ hl,path_zero,one_mul]
  have hh : Close p.d (pathProd x i) (pathProd y i) := (tr.prior _ hx _ hy _ e).product
  rw [ite_eq_right (not_le.mpr e),hh.coeff (by omega : n < p.d),sub_self]

end StanleyM3.Three

