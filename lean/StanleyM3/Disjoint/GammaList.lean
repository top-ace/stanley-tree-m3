module
public import StanleyM3.Disjoint.ExtraMoment

/-! Restoring the one missing moment by reading the next coefficient. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open Pairing (bracket)
open Moments (power elem rootsPoly rootsPoly_coeff)
variable {a m s c k n i j : ℕ} {l h u v : Multiset RTree} {x y z : RTree}
variable {q : Alpha a m s c k l h u v} {r : Record q} {strong : Bool}

theorem pow_edge {K : Type} [CommRing K] {F G : K[X]}
    (he : Close i F G) (hf : F.coeff 0 = 1) (hg : G.coeff 0 = 1) (n : ℕ) :
    (F^n).coeff i - (G^n).coeff i = n*(F.coeff i-G.coeff i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := (he.pow n).edge F
    have hk := he.edge (G^n)
    have hh' : (G^n).coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hg,one_pow]
    rw [hf,mul_one,ih] at hh
    rw [hh',mul_one,mul_comm F,mul_comm G (G^n)] at hk
    rw [pow_succ,pow_succ,Nat.cast_succ]
    linear_combination hh+hk

theorem coeff_extra (tr : Trail q strong r) (hd : r.disjoint) (hs : r.Quiet r.geo)
    (hn : n < m) (hi : i < r.d) :
    bracket l h (fun x => (r.Rseg x^n).coeff i * r.γ x^n) = 0 := by
  have hh := X_pow_dvd_iff.mp (extramoment tr hd hs hn) i hi
  rw [bracket_coeff] at hh
  simp only [Record.Γ,mul_pow,← map_pow C,coeff_mul_C] at hh
  exact hh

theorem gamma_next (tr : Trail q strong r) (hd : r.disjoint) (hs : r.Quiet r.geo)
    (hn : n < m) (hp : 0 < n) : bracket l h (fun x => r.γ x^(n+1)) = 0 := by
  obtain ⟨z,hz⟩ := q.exists_left
  have hz' : z ∈ l+h := by simp [hz]
  let b := (r.Rseg z^n).coeff r.geo - n*r.γ z
  have he (x) (hx : x ∈ l+h) :
      (r.Rseg x^n).coeff r.geo * r.γ x^n = b * r.γ x^n + n * r.γ x^(n+1) := by
    have hc : Close r.geo (r.Rseg x) (r.Rseg z) := by
      rw [Close,Record.Rseg,Record.Rseg,← map_sub]
      exact r.geo_agree hx hz'
    have hh := pow_edge hc (geom_zero (P_zero _)) (geom_zero (P_zero _)) n
    have ht (z) : (r.Rseg z).coeff r.geo = r.γ z := geom_coeff _ _
    rw [ht,ht] at hh
    unfold b
    linear_combination r.γ x^n * hh
  have hv := coeff_extra tr hd hs hn r.geo_lt
  rw [bracket_eq he,bracket_add,bracket_mul,bracket_mul,gamma_moment tr hd hs hn,mul_zero,zero_add] at hv
  exact (mul_eq_zero.mp hv).resolve_left (Nat.cast_ne_zero.mpr hp.ne')

theorem list_recover {K : Type} [CommRing K] [IsDomain K] [Algebra ℚ K]
    {f : RTree → K} (hl : l.card = m) (hh : h.card = m)
    (hm : ∀ i ≤ m, bracket l h (fun x => f x^i) = 0) : l.map f = h.map f := by
  obtain ⟨xs,hx⟩ := listing l hl
  obtain ⟨ys,hy⟩ := listing h hh
  have he (i) (hi : i ≤ m) : power (f ∘ xs) i = power (f ∘ ys) i := by
    have hv := hm i hi
    rw [bracket,list_sum hx,list_sum hy,sub_eq_zero] at hv
    exact hv
  have hp : rootsPoly (f ∘ xs) = rootsPoly (f ∘ ys) := by
    ext i
    rcases le_or_gt i m with hi|hi
    · rw [rootsPoly_coeff _ hi,rootsPoly_coeff _ hi,Moments.elem_of_power (fun j hj => he j
        (hj.trans (Nat.sub_le m i)))]
    rw [coeff_eq_zero_of_natDegree_lt (by rw [Moments.rootsPoly_degree]; exact hi),
      coeff_eq_zero_of_natDegree_lt (by rw [Moments.rootsPoly_degree]; exact hi)]
  rw [← roots_multiset_prod_X_sub_C (l.map f),← roots_multiset_prod_X_sub_C (h.map f),
    ← hx,← hy,Multiset.map_map,Multiset.map_map,Multiset.map_map,Multiset.map_map]
  exact congrArg roots hp

theorem gamma_list (tr : Trail q strong r) (hd : r.disjoint) (hs : r.Quiet r.geo) :
    l.map r.γ = h.map r.γ := by
  apply list_recover q.lenL q.lenR
  intro i hi
  rcases hi.eq_or_lt with he|he
  · have := q.three
    rw [show i=m-1+1 by omega]
    exact gamma_next tr hd hs (by omega) (by omega)
  exact gamma_moment tr hd hs he

end StanleyM3.Disjoint
