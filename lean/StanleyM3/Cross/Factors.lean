module
public import StanleyM3.Cross.Difference

/-! Removing powers of the two linear factors from a cross row. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

variable {a m s c k w i j n e r : ℕ} {l h u v t : Multiset RTree} {x y z : RTree}
variable {A B F G : R}

theorem zp (r : ℕ) : Prime (p r) := MvPolynomial.prime_X

theorem op (r : ℕ) : Prime (1+p r) :=
  HighCol.linear_prime (r := r) (by rw [map_add,MvPolynomial.pderiv_one,p,pderiv_X_self,zero_add])

theorem not_dvd_z (hf : pderiv r F = 0) (hn : F ≠ 0) : ¬p r ∣ F := by
  intro h
  have e := HighCol.linear_factor (show pderiv r (p r) = 1 from pderiv_X_self _)
    (show pderiv r (pderiv r F) = 0 by rw [hf,map_zero]) h
  exact hn (by simpa only [hf,mul_zero] using e)

theorem not_dvd_o (hf : pderiv r F = 0) (hn : F ≠ 0) : ¬1+p r ∣ F := by
  intro h
  have e := HighCol.linear_factor (show pderiv r (1+p r) = 1 by
    rw [map_add,MvPolynomial.pderiv_one,p,pderiv_X_self,zero_add])
    (show pderiv r (pderiv r F) = 0 by rw [hf,map_zero]) h
  exact hn (by simpa only [hf,mul_zero] using e)

theorem z_not_o (r : ℕ) : ¬p r ∣ 1+p r :=
  fun h => (zp r).not_dvd_one ((dvd_add_left (dvd_refl _)).mp h)

theorem o_not_z (r : ℕ) : ¬1+p r ∣ p r :=
  fun h => (op r).not_dvd_one ((dvd_add_left h).mp (dvd_refl _))

def rank (k : ℕ) (x y : RTree) : ℕ :=
  if kind k y = kind k x then rho x y else contact k x y

def principal (k : ℕ) (x y : RTree) : R :=
  if kind k y = kind k x then layer (tailQ y-tailQ x) (rho x y)
  else gamma k (contact k x y) y - gamma k (contact k x y) x

def multiplier (a k : ℕ) (x y : RTree) : R :=
  if kind k y = kind k x then
    if tag k y = tag k x then 1 else 1+p (a-k)
  else p (a-k)

theorem multiplier_ne (a k : ℕ) (x y : RTree) : multiplier a k x y ≠ 0 := by
  unfold multiplier
  split_ifs
  · exact one_ne_zero
  · exact (op _).ne_zero
  exact (zp _).ne_zero

theorem rank_le (hp : k ≤ rho x y) (hc : kind k y ≠ kind k x → contact k x y < k) :
    rank k x y ≤ rho x y := by
  unfold rank
  split
  · exact le_rfl
  next h => exact (hc h).le.trans hp

variable (q : Mixed a m s c k l h u v)
include q

theorem Mixed.tag_diff (hx : x ∈ l) (hy : y ∈ h) (hn : tag k y ≠ tag k x) :
    rho x y = k := by
  refine le_antisymm ?_ (q.row_min hx hy q.failure.prefix)
  by_contra! hf
  have hs := starts (sub_ne_zero.mpr (show y.P ≠ x.P from fun e =>
    q.separate hx hy (P_injective e.symm)))
  exact hn (agree_sub.mp hs.1 k hf)

theorem Mixed.principal_tag (hx : x ∈ l) (hy : y ∈ h) (he : kind k y = kind k x)
    (hn : tag k y ≠ tag k x) : principal k x y = tag k y-tag k x := by
  have hk : k < a := by have := q.half; omega
  rw [principal,ite_eq_left he,q.tag_diff hx hy hn,layer_sub,
    tail_prefix (q.right y hy) k hk,tail_prefix (q.left x hx) k hk]
  rfl

theorem Mixed.factor (hx : x ∈ l) (hy : y ∈ h) :
    At (line a k y-line a k x) (rank k x y) (multiplier a k x y * principal k x y) := by
  have hx' : x ∈ l+h := by simp [hx]
  have hy' : y ∈ l+h := by simp [hy]
  by_cases he : kind k y = kind k x
  · by_cases ht : tag k y = tag k x
    · rw [q.equal_tag hx' hy' he ht,rank,multiplier,principal,
        ite_eq_left he,ite_eq_left he,ite_eq_left he,ite_eq_left ht,one_mul]
      exact ⟨agree_iff.mp (agree_sub.mp
        (rho_start (q.left x hx) (q.right y hy) (q.separate hx hy)).1),rfl⟩
    rw [q.principal_tag hx hy he ht,rank,multiplier,ite_eq_left he,ite_eq_left he,
      ite_eq_right ht,q.tag_diff hx hy ht]
    exact q.inside hx' hy' he
  rw [rank,principal,multiplier,ite_eq_right he,ite_eq_right he,ite_eq_right he]
  exact q.outside hx' hy' he

theorem Mixed.principal_ne (hx : x ∈ l) (hy : y ∈ h) : principal k x y ≠ 0 := by
  unfold principal
  split
  · exact (rho_start (q.left x hx) (q.right y hy) (q.separate hx hy)).2
  next hn => exact gamma_ne hn

theorem Mixed.trail (hx : x ∈ l) (hy : y ∈ h) :
    (line a k y-line a k x).trailingCoeff = multiplier a k x y * principal k x y :=
  (q.factor hx hy).trail (mul_ne_zero (multiplier_ne a k x y) (q.principal_ne hx hy))

theorem Mixed.principal_pd (hx : x ∈ l) (hy : y ∈ h) : pderiv (a-k) (principal k x y) = 0 := by
  have hk : k < a-k := by have := q.half; omega
  have hx' : x ∈ l+h := by simp [hx]
  have hy' : y ∈ l+h := by simp [hy]
  by_cases he : kind k y = kind k x
  · by_cases ht : tag k y = tag k x
    · have hm : a-k < a := by have := q.positive; have := q.half; omega
      have hs : pderiv (a-k) (tailQ y-tailQ x) = 0 := by
        rw [map_sub,slope_tail (q.right y hy) hm,slope_tail (q.left x hx) hm,
          q.slope_sub hx' hy',he,ht,sub_self,sub_self,add_zero]
      rw [principal,ite_eq_left he,Connected.pderiv_layer,hs]
      simp [layer]
    rw [q.principal_tag hx hy he ht,map_sub,tag_pd hk,tag_pd hk,sub_self]
  have hl := (q.contact_lt hx' hy' he).trans hk
  rw [principal,ite_eq_right he,map_sub,gamma_pd _ hl,gamma_pd _ hl,sub_self]

theorem Mixed.regular (hx : x ∈ l) (hy : y ∈ h) (he : kind k y = kind k x) :
    ¬p (a-k) ∣ (line a k y-line a k x).trailingCoeff := by
  rw [q.trail hx hy,(zp _).dvd_mul,multiplier,ite_eq_left he]
  refine not_or.mpr ⟨?_,not_dvd_z (q.principal_pd hx hy) (q.principal_ne hx hy)⟩
  split
  · exact (zp _).not_dvd_one
  exact z_not_o _

theorem Mixed.tag_divides (hx : x ∈ l) (hy : y ∈ h) :
    1+p (a-k) ∣ (line a k y-line a k x).trailingCoeff ↔
      kind k y = kind k x ∧ tag k y ≠ tag k x := by
  rw [q.trail hx hy,(op _).dvd_mul,
    or_iff_left (not_dvd_o (q.principal_pd hx hy) (q.principal_ne hx hy)),multiplier]
  split_ifs <;> simp_all only [ne_eq,not_true_eq_false,
    and_false,and_self,not_false_eq_true, (op _).not_dvd_one, o_not_z,
    false_and, dvd_refl]

end StanleyM3.Cross
