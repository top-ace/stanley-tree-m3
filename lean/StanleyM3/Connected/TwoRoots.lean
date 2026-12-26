module
public import StanleyM3.Connected.FirstLayer
public import StanleyM3.Connected.Bounds

/-! The two formal roots of §2, Lemma (direct). At a direct r-branch
one gets the lower bound on the boundary order of K. At a chosen maximal
branch the same order computes the sum of the first-layer degrees. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Connected
open Polynomial RTree
variable {s t l h : Multiset RTree} {x y : RTree}
variable {a r v b κ w : ℕ} {ell width : RTree → ℕ}

theorem sample_K_root {z : RTree} (hz : z ∈ s+l) (t h : Multiset RTree) :
    (sample (zeta z) (K s t l h)).order =
      (sample (zeta z) (branchProduct t)).order +
      (sample (zeta z) (branchProduct h)).order := by
  rw [K,map_sub,sample_product_zero hz,zero_sub,PowerSeries.order_neg,
    branchProduct_add,map_mul,PowerSeries.order_mul]

/-- At the direct r-branch root each large factor opposite has order r. -/
theorem direct_lower (hy : y ∈ l) (hyo : y.order = r) (hra : r < a)
    (ht : ∀ u ∈ t, u.order = a) (he : total l = total h)
    (hk : X^κ ∣ xi (forest l-forest h))
    (hv : ZLead (K s t l h) v b) (hb : b < r) :
    κ + t.card ≤ v := by
  have hu := sample_order_ge (zeta_order y) (forest_ZLow he hk)
  rw [hyo,map_sub,sample_product_zero hy,zero_sub,PowerSeries.order_neg] at hu
  have hz : (sample (zeta y) (branchProduct t)).order = ((r*t.card:ℕ):ℕ∞) := by
    have ht' := sample_product_order t (zeta y) (fun _ => r)
      (fun u hu => by
        rw [sample_larger (show y.order < u.order by rw [hyo,ht u hu]; exact hra),hyo])
    simpa [nsmul_eq_mul,Nat.mul_comm] using ht'
  have hK := sample_order (zeta_order y) hv (hb.trans_eq hyo.symm)
  rw [sample_K_root (s := s) (l := l) (Multiset.mem_add.mpr (.inr hy)),hyo,hz] at hK
  have hk' : r*(κ+t.card) ≤ r*v+b := by
    have hsum := add_le_add (le_refl ((r*t.card:ℕ):ℕ∞)) hu
    rw [hK,← Nat.cast_add,Nat.add_comm (r*t.card),← Nat.mul_add] at hsum
    exact_mod_cast hsum
  by_contra! hlt
  have hmul := Nat.mul_le_mul_left r (show v+1 ≤ κ+t.card from hlt)
  rw [Nat.mul_succ] at hmul
  omega

/-- A single opposite factor at a root of equal size. -/
theorem cross_order (hx : x.order = a) (hy : y.order = a)
    (hl : XiLead (y.P-x.P) v w) :
    (sample (zeta x) (branch y)).order = ((a*v+(a-w):ℕ):ℕ∞) := by
  have hw := hl.size hx hy
  have hs := sample_order (zeta_order x) (hl.S_sub hx hy) (by omega)
  have hsub : S y-S x = branch y - branch x := by rw [branch,branch,add_sub_add_left_eq_sub]
  rwa [hsub,map_sub,zeta_root,sub_zero,hx] at hs

theorem cross_sum (hx : x.order = a) (ht : ∀ u ∈ t, u.order = a)
    (hf : ∀ u ∈ t, XiLead (u.P-x.P) (ell u) (width u)) :
    (t.map (fun u => a * ell u + (a - width u))).sum + (t.map width).sum =
      a*((t.map ell).sum + t.card) := by
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons u t ih =>
    have hmem := Multiset.mem_cons_self u t
    have hbound := ((hf u hmem).size hx (ht u hmem)).2
    have hsum := ih (fun z hz => ht z (Multiset.mem_cons_of_mem hz))
      (fun z hz => hf z (Multiset.mem_cons_of_mem hz))
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.mul_add,
      Nat.mul_one] at hsum ⊢
    omega

/-- At a maximal branch root all opposite smaller factors have their
ordinary size as order. The displayed equality has no truncated subtraction. -/
theorem maximal_identity (hx : x ∈ s) (hxo : x.order = a)
    (ht : ∀ u ∈ t, u.order = a) (hh : ∀ u ∈ h, u.order < a)
    (he : total l = total h) (hκ : (t.map ell).sum = κ)
    (hf : ∀ u ∈ t, XiLead (u.P-x.P) (ell u) (width u))
    (hv : ZLead (K s t l h) v b) (hb : b < a) :
    a*v+b+(t.map width).sum = total l+a*(κ+t.card) := by
  have hs : (sample (zeta x) (branchProduct h)).order = (total h:ℕ∞) :=
    sample_product_order h (zeta x) order (fun u hu =>
      sample_smaller ((hh u hu).trans_eq hxo.symm))
  have hc := sample_product_order t (zeta x) (fun u => a*ell u + (a-width u))
    (fun u hu => cross_order hxo (ht u hu) (hf u hu))
  have hK := sample_order (zeta_order x) hv (hb.trans_eq hxo.symm)
  rw [sample_K_root (s := s) (l := l) (Multiset.mem_add.mpr (.inl hx)),hxo,hc,hs,
    ← Nat.cast_add,Nat.cast_inj,← he] at hK
  have hsum := cross_sum hxo ht hf
  rw [hκ] at hsum
  omega

/-- The two-root estimate W ≤ s. The only unmarked data required are
divisibility of the smaller-forest difference by ξ^κ, and the first
ξ-layers of the differences across one row with exponents summing to κ. -/
theorem two_roots (hy : y ∈ l) (hyo : y.order = r) (hra : r < a)
    (hx : x ∈ s) (hxo : x.order = a)
    (ht : ∀ u ∈ t, u.order = a) (hh : ∀ u ∈ h, u.order < a)
    (he : total l = total h) (hne : node (s+l) ≠ node (t+h))
    (hd : (K s t l h).natDegree < r) (hk : X^κ ∣ xi (forest l-forest h))
    (hκ : (t.map ell).sum = κ)
    (hf : ∀ u ∈ t, XiLead (u.P-x.P) (ell u) (width u)) :
    (t.map width).sum ≤ total l := by
  obtain ⟨v,b,hv⟩ := exists_ZLead (K_ne hne)
  have hb := hv.bound.trans_lt hd
  have hlow := direct_lower hy hyo hra ht he hk hv hb
  have hmax := maximal_identity hx hxo ht hh he hκ hf hv (hb.trans hra)
  have hmul := Nat.mul_le_mul_left a hlow
  omega

end StanleyM3.Connected

