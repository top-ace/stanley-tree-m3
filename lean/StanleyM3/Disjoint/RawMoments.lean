module
public import StanleyM3.Disjoint.Increments

/-! The normalized joint moments in the original variables. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3
open MvPolynomial (pderiv)
open Obstruction (skipCost skipCost_coeff)
open Pairing (bracket)
variable {a m s c k i j n : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {S : Finset ℕ} {d : ℕ → ℕ} {F G : R}

theorem skip_map {K L : Type} [CommRing K] [CommRing L] (π : K →+* L)
    (F : K[X]) (k : ℕ) : (skipCost k F).map π = skipCost k (F.map π) := by
  ext i
  rw [coeff_map,skipCost_coeff,skipCost_coeff,coeff_map]

theorem Joint.map {K L : Type} [CommRing K] [CommRing L] {ι : Type} {S : Finset ι}
    {A : RTree → K[X]} {B : ι → RTree → K[X]} (hJ : Joint l h k m A S B)
    (π : K →+* L) : Joint l h k m (fun x => (A x).map π) S
    (fun i x => (B i x).map π) := by
  intro js hs n hn
  have hh := map_dvd (mapRingHom π) (hJ js hs n hn)
  rw [map_pow,bracket_map] at hh
  have hv (P : K[X]) : mapRingHom π P = P.map π := rfl
  simpa only [hv,Polynomial.map_X,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_list_prod,List.map_map,Function.comp_def] using hh

theorem Joint.alone {K : Type} [CommRing K] {A : RTree → K[X]}
    {B : ℕ → RTree → K[X]} (hJ : Joint l h k m A S B)
    (hi : i ∈ S) (hn : 1+n < m) : X^k ∣ bracket l h (fun x => B i x * A x^n) := by
  simpa using hJ [i] (by simpa using hi) n hn

theorem Joint.single {K : Type} [CommRing K] {A : RTree → K[X]}
    {B : ℕ → RTree → K[X]} (hJ : Joint l h k m A S B)
    (hi : i ∈ S) (hm : 1 < m) : X^k ∣ bracket l h (B i) := by
  simpa using hJ.alone (n := 0) hi hm

theorem Joint.pair {K : Type} [CommRing K] {A : RTree → K[X]}
    {B : ℕ → RTree → K[X]} (hJ : Joint l h k m A S B)
    (hi : i ∈ S) (hj : j ∈ S) (hm : 2 < m) :
    X^k ∣ bracket l h (fun x => B i x * B j x) := by
  simpa using hJ [i,j] (by simp [hi,hj]) 0 hm

theorem quadratic_zero (ho : x.order = a) (he : a < i+j) (hi : i ≤ a) :
    pderiv j (pderiv i x.Q) = 0 :=
  Connected.pderiv_of_degree ((pd_bound ((bounds x).1.trans_eq ho) i).trans_lt (by omega))

theorem cubic_zero (ho : x.order = a) (he : a < i+j+n) (hn : 0 < n) :
    pderiv n (pderiv j (pderiv i x.Q)) = 0 :=
  Connected.pderiv_of_degree ((pd_bound (pd_bound ((bounds x).1.trans_eq ho) i) j).trans_lt
    (by omega))

theorem base_id (F : R) : base (AlgHom.id ℚ R) F = wt F := by
  ext i
  rw [base_coeff]; rfl

def rawA (k : ℕ) (x : RTree) := skipCost k (wt x.Q)
def rawB (d : ℕ → ℕ) (i : ℕ) (x : RTree) := skipCost (d i) (wt (pderiv i x.Q))

theorem raw_moments (q : Alpha a m s c k l h u v)
    (hb : ∀ i ∈ S, d i ≤ k)
    (hh : ∀ i ∈ S, i ≤ a ∧ a < 2*i)
    (hc : ∀ x ∈ l+h, ∀ y ∈ l+h, ∀ i ∈ S, Agree (d i) (pderiv i x.Q) (pderiv i y.Q)) :
    Joint l h k m (rawA k) S (rawB d) := by
  have he (x) (hx : x ∈ l+h) (y) (hy : y ∈ l+h) (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      pderiv j (pderiv i (x.Q-y.Q)) = 0 := by
    have hg : a < i+j := by have := hh i hi; have := hh j hj; omega
    rw [map_sub,map_sub,quadratic_zero (q.maximal _ hx) hg (hh i hi).1,
      quadratic_zero (q.maximal _ hy) hg (hh i hi).1,sub_zero]
  have hw : Marks (AlgHom.id ℚ R) k (l+h) S d := by
    refine ⟨fun i => wt_p i,hb,?_,?_,?_⟩
    · intro x hx y hy i hi
      rw [map_sub]
      exact base_agree _ (hc x hx y hy i hi)
    · intro x hx y hy i hi j hj
      rw [he x hx y hy i hi j hj,map_zero]
    intro x hx y hy i hi j hj z _
    rw [he x hx y hy i hi j hj,map_zero]
  have hA : bare (AlgHom.id ℚ R) k = rawA k := by funext z; rw [bare,base_id,rawA]
  have hB : slope (AlgHom.id ℚ R) d = rawB d := by funext i z; rw [slope,base_id,rawB]
  rw [← hA,← hB]
  exact alphamom q hw

end StanleyM3.Disjoint
