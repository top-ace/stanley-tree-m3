module
public import StanleyM3.Cross.Pole

/-! One pole of the divided difference excludes every repeated matched type.
This argument works equally for repeated occurrences of a single branch. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

variable {a m s c k w i j n e r : ℕ} {l h u v t : Multiset RTree} {x y z : RTree}
variable {A B F G : R}

theorem two_occurrences (hn : 1 < (l.map (kind k)).count (kind k x)) :
    ∃ y z t, l = y ::ₘ z ::ₘ t ∧ kind k y = kind k x ∧ kind k z = kind k x := by
  obtain ⟨y,hy,he⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp (Nat.zero_lt_of_lt hn))
  obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem hy
  rw [Multiset.map_cons,Multiset.count_cons,he,ite_eq_left rfl] at hn
  obtain ⟨z,hz,hz'⟩ := Multiset.mem_map.mp
    (Multiset.count_pos.mp (show 0 < (s.map (kind k)).count (kind k x) by omega))
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hz
  exact ⟨y,z,t,rfl,he,hz'⟩

variable (q : Mixed a m s c k l h u v)
include q

theorem Mixed.fixed_outside (hz : z ∈ l) (he : kind k z = kind k x)
    (hy : y ∈ outer h k x) :
    At (line a k y-line a k z) (contact k x y) (p (a-k)*principal k x y) := by
  obtain ⟨hy,hne⟩ := Multiset.mem_filter.mp hy
  have hd := q.outside (x:=z) (y:=y) (by simp [hz]) (by simp [hy]) (by rwa [he])
  rw [principal,ite_eq_right hne]
  unfold contact gamma at hd ⊢
  rwa [he] at hd

theorem Mixed.single (qr : Rows (line a k) l h w) (hx : x ∈ h) (hn : 0 < n)
    (hm : ∀ y ∈ h, kind k y ≠ kind k x → contact k x y ≤ n)
    (hi : invSum (outer h k x) (contact k x) (principal k x) n ≠ 0) :
    (l.map (kind k)).count (kind k x) ≤ 1 := by
  by_contra! h₂
  obtain ⟨b,z,t,hl,hb,hz⟩ := two_occurrences h₂
  have hb' : b ∈ l := by rw [hl]; simp
  have hz' : z ∈ l := by rw [hl]; simp
  refine pole (r:=a-k) qr ⟨t,hl⟩ (outer_add h k x).symm hn ?_ hi ?_
  · intro y hy
    obtain ⟨hy',hd⟩ := Multiset.mem_filter.mp hy
    refine ⟨hm y hy' hd,?_,?_,q.fixed_outside hb' hb hy,q.fixed_outside hz' hz hy⟩
    · rw [principal,ite_eq_right hd]
      exact gamma_ne hd
    have hlt := (q.contact_lt (x:=x) (y:=y) (by simp [hx]) (by simp [hy']) hd).trans
      (show k < a-k by have := q.half; omega)
    rw [principal,ite_eq_right hd,map_sub,gamma_pd _ hlt,gamma_pd _ hlt,sub_self]
  rw [HighCol.prime_cross_iff (zp _)]
  rintro ⟨y,hy,hd⟩
  obtain ⟨hy,he⟩ := Multiset.mem_filter.mp hy
  exact q.regular hz' hy (he.trans hz.symm) hd

theorem Mixed.simple (qr : Rows (line a k) l h w) (ql : Rows (line a k) h l w) :
    (l.map (kind k)).Nodup := by
  obtain ⟨n,hn,hm,x,hx,hi⟩ := critical (q.right_vary qr)
  apply Multiset.nodup_iff_count_le_one.mpr
  intro c
  by_cases hc : c ∈ l.map (kind k)
  · obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp (q.cover qr hc)
    rw [q.swap.same_count ql hy hx]
    exact q.single qr hx hn (hm x hx) hi
  rw [Multiset.count_eq_zero.mpr hc]
  exact Nat.zero_le _

theorem Mixed.matching : l.map (kind k) = h.map (kind k) ∧ (l.map (kind k)).Nodup := by
  obtain ⟨w,b⟩ := q.account
  obtain ⟨qr,ql⟩ := q.rows b
  have hl := q.simple qr ql
  have hh := q.swap.simple ql qr
  refine ⟨Multiset.ext.mpr ?_,hl⟩
  intro c
  by_cases hc : c ∈ l.map (kind k)
  · exact (Multiset.count_eq_one_of_mem hl hc).trans
      (Multiset.count_eq_one_of_mem hh (q.cover qr hc)).symm
  exact (Multiset.count_eq_zero.mpr hc).trans
    (Multiset.count_eq_zero.mpr (fun h => hc (q.swap.cover ql h))).symm

end StanleyM3.Cross
