module
public import StanleyM3.Three.Observations

/-! Shorter normalizations and common scalar multiples of marked
columns are again observable by the moment comparison. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a m s c k l h u v} {p z : Record q}

variable {f g : RTree → R}

def columnAt (n : ℕ) (f : RTree → R) (z : RTree) := tail n (f z)

theorem restore_tail (he : Agree n F G) :
    wt F - wt G = X^n * (tail n F - tail n G) :=
  skip_sub (by rw [← map_sub];exact agree_iff.mp he)

theorem change_tail (he : Agree d F G) (hn : n ≤ d) :
    tail n F - tail n G = X^(d-n)*(tail d F-tail d G) := by
  apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero : (X:R[X]) ≠ 0))
  rw [← restore_tail (he.mono hn),← mul_assoc,← pow_add,Nat.add_sub_of_le hn,← restore_tail he]

theorem scalar_tail (he : Agree n F G) (A : R) :
    tail n (A*F) - tail n (A*G) = wt A*(tail n F-tail n G) := by
  apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero : (X:R[X]) ≠ 0))
  rw [← restore_tail ((Agree.refl n A).mul he),mul_left_comm,← restore_tail he,
    map_mul,map_mul,mul_sub]

theorem tail_sub (n : ℕ) (F G : R) : tail n (F-G) = tail n F-tail n G := by
  ext i : 2
  rw [tail_coeff,coeff_sub,tail_coeff,tail_coeff,StanleyM3.Path.layer_sub]

theorem tail_precision (he : Agree (n+i) F G) : X^i ∣ tail n F-tail n G := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [coeff_sub,tail_coeff,tail_coeff,he _ (by omega),sub_self]

theorem tail_pure (he : Pure n A) (F : R) : tail n (F*A) = C A * wt F := by
  apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero : (X:R[X]) ≠ 0))
  have hh : Agree n (F*A) 0 := (weight_pure he).low.vanish_right _
  have ht : tail n 0 = 0 := by
    ext i : 2
    rw [tail_coeff,coeff_zero,(WeightAt.zero _).value]
  have hs := restore_tail hh
  rw [map_zero,sub_zero,ht,sub_zero] at hs
  rw [← hs,map_mul,he]
  ring

theorem Observable.mark (q : Alpha a m s c k l h u v) (hi : 2*i < a) (hn : n ≤ k)
    (hc : ∀ x ∈ l+h, ∀ y ∈ l+h, Agree n (markRow i x) (markRow i y)) :
    Observable a k l h (columnAt n (markRow i)) := by
  classical
  let d := normAt l h k (a-i)
  have hd : n ≤ d := by
    refine Nat.le_findGreatest hn ?_
    intro x hx y hy
    rw [← E_eq (q.maximal _ hx),← E_eq (q.maximal _ hy)]
    exact hc x hx y hy
  have hm : Observable a k l h (columnAt d (markRow i)) := by
    have hu : a-i ∈ marksBy a := by rw [marksBy,Finset.mem_filter,Finset.mem_range]; omega
    apply (Observable.atom (Atom.marked hu)).congr
    intro z hz
    rw [columnAt,markRow,E_eq (q.maximal _ hz)]
    rfl
  obtain ⟨x,hx⟩ := q.exists_left
  have hx' : x ∈ l+h := by simp [hx]
  let A := tail n (markRow i x) - X^(d-n)*tail d (markRow i x)
  apply ((hm.scale (X^(d-n))).plus (fixed _ _ _ _ A)).congr
  intro z hz
  have he : Agree d (markRow i z) (markRow i x) := by
    rw [markRow,markRow,E_eq (q.maximal _ hz),E_eq (q.maximal _ hx')]
    exact uniform_at _ _ _ _ z hz _ hx'
  unfold A columnAt
  linear_combination -(change_tail he hd)

theorem Observable.scalar (q : Alpha a m s c k l h u v)
    (hf : Observable a k l h (columnAt n f))
    (hc : ∀ x ∈ l+h, ∀ y ∈ l+h, Agree n (f x) (f y)) (A : R) :
    Observable a k l h (columnAt n (fun x => A*f x)) := by
  obtain ⟨x,hx⟩ := q.exists_left
  have hx' : x ∈ l+h := by simp [hx]
  let B := tail n (A*f x) - wt A * tail n (f x)
  apply ((hf.scale (wt A)).plus (fixed _ _ _ _ B)).congr
  intro z hz
  unfold B columnAt
  linear_combination -(scalar_tail (hc z hz x hx') A)

theorem mark_agree (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Agree p.raw (markRow p.b x) (markRow p.b y) :=
  ((mark_route p hx).mono p.raw_lt.le).trans
    ((route_agree tr hx hy).trans ((mark_route p hy).mono p.raw_lt.le).symm)

theorem observe (tr : Trail q true p) :
    Observable a k l h (columnAt p.raw (markRow p.b)) :=
  Observable.mark q p.half (below_k tr).le fun _ hx _ hy => mark_agree tr hx hy

end StanleyM3.Three

