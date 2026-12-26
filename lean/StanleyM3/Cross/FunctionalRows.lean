module
public import StanleyM3.Cross.Functional

@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path Finset
open scoped Classical
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
variable {a m s c k w H J n d e δ σ α β b j r q K : ℕ} {l h u v : Multiset RTree}
variable {x y W : Fin 3 → RTree} {P : Fin 3 → List RTree}
variable (p₀ : Probe a s c k w H J d e δ σ l h u v x y W P)

/-- Average after setting the top variable p_a to zero. -/
def pairedMean (a : ℕ) (x y : Fin 3 → RTree) : ΦVector :=
  (2:ΦRing)⁻¹ • (seriesVec (cutQ x) + seriesVec (cutQ y)) -
    geometricSeries (geom (p a)) • (1:ΦVector)

theorem seriesVec_sub (L M : TripleSeries) :
    seriesVec (L-M)=seriesVec L-seriesVec M := by
  funext i;rw [seriesVec,Pi.sub_apply,map_sub];rfl

include p₀

theorem Probe.full_mark (hb : b ≤ J) (hr : r ≤ k)
    (he : ∀ i,Close r (cutE a b x i) (cutE a b x 0)) :
    varT^(k+r) ∣ recordFunctional (gapE a (J+δ) x y) σ (seriesVec (cutE a b x)) := by
  rw [phi_low p₀.vector.low,← add_assoc]
  by_cases hh : k≤b
  · exact p₀.test (by have := p₀.distance;omega) (.inl hb) hr (hr.trans hh) he
  have h (i : Fin 3) : cutE a b x i = cutE a b x 0 := by
    have hu := p₀.failure.before.marks b (by omega) _ (p₀.left_mem i) _ (p₀.left_mem 0)
    exact congrArg geom hu
  rw [dot3]
  simp_rw [h,← sum_mul]
  exact dvd_mul_of_dvd_left (mono_dvd p₀.total (by omega)) _

theorem Probe.phi_total : varT^(2*k) ∣ recordFunctional (gapE a (J+δ) x y) σ 1 := by
  have he : (1:ΦVector)=seriesVec 1 := by funext i;simp [seriesVec]
  rw [he,phi_low p₀.vector.low]
  simpa only [dot3,Pi.one_apply,mul_one] using p₀.total

theorem Probe.phi_inverse_path : varT^(J+δ-σ) ∣
    recordFunctional (gapE a (J+δ) x y) σ (seriesVec (cutC J x))⁻¹ := by
  rw [phi_inverse p₀.vector.low (cutC_zero x J),Nat.add_sub_of_le (by have := p₀.stop;omega)]
  apply (reciprocal_close p₀.jump (cutC J x)).dvd
  rw [reciprocal_sum,p₀.zero_sum,mul_zero]
  exact dvd_zero _

theorem Probe.phi_mean (hq : ∀ i, q ≤ orders x y i) :
    varT^(min (2*k) (q-σ)) ∣ recordFunctional (gapE a (J+δ) x y) σ (pairedMean a x y) := by
  let F := gapE a (J+δ) x y
  let R := recordFunctional F σ
  let c := min (2*k) (q-σ)
  have hs := p₀.stop
  have h₀ : varT^c ∣ R 1 := dvd_trans (pow_dvd_pow _ (min_le_left ..)) p₀.phi_total
  have hx : varT^c ∣ R (seriesVec (cutQ x)) := by
    rw [show R=recordFunctional F σ from rfl,phi_low p₀.vector.low]
    have hh := (p₀.cubic p₀.stop p₀.first (le_max_left (J+δ) q)
      (fun i => max_le (p₀.limit i) (hq i))).mean
    exact mono_dvd hh (by unfold c;omega)
  have hy : varT^c ∣ R (seriesVec (cutQ y)) := by
    apply (dvd_sub_right hx).mp
    rw [← map_sub,← seriesVec_sub,show R=recordFunctional F σ from rfl,phi_low p₀.vector.low]
    exact mono_dvd (p₀.vector.low.dot (p₀.q_low hq)) (by unfold c;omega)
  change varT^c ∣ R _
  rw [pairedMean,map_sub,map_smul,map_smul,map_add,smul_eq_mul,smul_eq_mul]
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_add hx hy) _) (dvd_mul_of_dvd_right h₀ _)


/-- Largest order, capped by k, through which all three entries agree. -/
def commonDepth (k : ℕ) (E : TripleSeries) :=
  ((range (k+1)).filter fun n => ∀ i j, Close n (E i) (E j)).sup id

omit p₀ in
theorem commonDepth_spec (k : ℕ) (E : TripleSeries) :
    commonDepth k E ≤ k ∧ (∀ i j,Close (commonDepth k E) (E i) (E j)) ∧
    ∀ n, n ≤ k → (∀ i j,Close n (E i) (E j)) → n ≤ commonDepth k E := by
  let S := (range (k+1)).filter fun n => ∀ i j,Close n (E i) (E j)
  have hs : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),by intro i j;simp [Close]⟩⟩
  obtain ⟨n,hn,he⟩ := Finset.exists_mem_eq_sup S hs id
  have hi := mem_filter.mp hn
  change commonDepth k E=n at he
  refine ⟨he.le.trans (Nat.le_of_lt_succ (mem_range.mp hi.1)),by rw [he];exact hi.2,?_⟩
  intro l hl h
  exact le_sup (f:=id) (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hl),h⟩)

theorem Probe.phi_mark (hb : b ≤ J) :
    varT^(k+commonDepth k (cutE a b x)) ∣
      recordFunctional (gapE a (J+δ) x y) σ (seriesVec (cutE a b x)) := by
  have he := commonDepth_spec k (cutE a b x)
  exact p₀.full_mark hb he.1 fun i => he.2.1 i 0

end StanleyM3.Cross
