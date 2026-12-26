module
public import StanleyM3.Disjoint.PositivePole

/-! A projected power-sum comparison gives equality of every
genuine-root evaluation at the same precision. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
variable {U : Fin m → V} {a b c : ℚ} {F G : Form} {s t : List Form}
open Polynomial
variable {K : Type} [CommRing K]
open Moments (rootsPoly)
variable {f g : Fin m → K[X]} {I : Finset (Fin m)} {N t : ℕ} {x y : K[X]}

def block (f : Fin m → K[X]) (I : Finset (Fin m)) :=
  ∏ i ∈ I, (X-C (f i))

def SumClose (N : ℕ) (f g : Fin m → K[X]) := ∀ j < m, Close N
  (∑ i, (f i)^j) (∑ i, (g i)^j)

def Positive (N : ℕ) (f g : Fin m → K[X]) := ∀ j, 0 < j →
  X^N ∣ (block f univ - block g univ).coeff j

theorem block_roots {L : Type} [CommRing L] (π : K[X] →+* L) (f : Fin m → K[X]) :
    (block f univ).map π = rootsPoly (fun i => π (f i)) := by
  rw [block,Polynomial.map_prod]; simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  rfl

theorem SumClose.positive [Algebra ℚ K] (h : SumClose N f g) : Positive N f g := by
  let J := Ideal.span ({(X:K[X])^N} : Set K[X])
  let π := Ideal.Quotient.mk J
  have hh (j) (hj : j<m) :
      Moments.power (fun i => π (f i)) j = Moments.power (fun i => π (g i)) j := by
    have he := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (h j hj))
    rw [map_sub,map_sum,map_sum,sub_eq_zero] at he
    simpa only [Moments.power,map_pow] using he
  intro j hj
  have hz : π ((block f univ-block g univ).coeff j) = 0 := by
    by_cases hπ : Nontrivial (K[X] ⧸ J)
    · obtain ⟨a,ha⟩ := Moments.constant_of_powers hh
      rw [← coeff_map π,Polynomial.map_sub,block_roots,block_roots,ha,coeff_C,
        ite_eq_right hj.ne']
    exact (not_nontrivial_iff_subsingleton.mp hπ).elim _ _
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)

theorem Positive.eval_eq (h : Positive N f g) (x y : K[X]) :
    Close N ((block f univ - block g univ).eval x)
      ((block f univ - block g univ).eval y) := by
  rw [eval_eq_sum_range,eval_eq_sum_range]
  apply Close.sum
  intro j _
  rcases j.eq_zero_or_pos with rfl|hp
  · rw [pow_zero,pow_zero];exact Close.refl ..
  exact Close.of_dvd (dvd_mul_of_dvd_left (h _ hp) _) (dvd_mul_of_dvd_left (h _ hp) _)

def row (f g : Fin m → K[X]) (i : Fin m) := ∏ j, (f i-g j)
def col (f g : Fin m → K[X]) (j : Fin m) := ∏ i, (g j-f i)

theorem block_at (f g : Fin m → K[X]) (i : Fin m) :
    (block f univ - block g univ).eval (f i) = -row f g i := by
  change (rootsPoly f - rootsPoly g).eval _ = _
  rw [eval_sub,Moments.rootsPoly_at,Moments.eval_rootsPoly,zero_sub]
  rfl

theorem block_other (f g : Fin m → K[X]) (j : Fin m) :
    (block f univ - block g univ).eval (g j) = col f g j := by
  change (rootsPoly f - rootsPoly g).eval _ = _
  rw [eval_sub,Moments.rootsPoly_at,Moments.eval_rootsPoly,sub_zero]
  rfl

theorem Positive.rows (h : Positive N f g) (i j : Fin m) :
    Close N (row f g i) (row f g j) := by
  have he := h.eval_eq (f i) (f j)
  rw [block_at,block_at,Close,← neg_sub_neg,neg_neg,neg_neg] at he
  exact Close.symm he

theorem Positive.cols (h : Positive N f g) (i j : Fin m) :
    Close N (-row f g i) (col f g j) := by
  have he := h.eval_eq (f i) (g j)
  rwa [block_at,block_other] at he

theorem Positive.constant (h : Positive N f g) (i : Fin m) :
    Close N ((block f univ-block g univ).coeff 0) (-row f g i) := by
  have he := h.eval_eq 0 (f i)
  rw [← coeff_zero_eq_eval_zero,block_at] at he
  exact he


def slice (F : K[X][X]) (t : ℕ) := (Bivariate.swap F).coeff t

theorem slice_coeff (F : K[X][X]) (t j : ℕ) :
    (slice F t).coeff j = (F.coeff j).coeff t := switched_coeff ..

theorem slice_zero (F : K[X][X]) :
    slice F 0 = F.map (evalRingHom 0) := by
  ext j
  rw [slice_coeff,coeff_map,coe_evalRingHom,coeff_zero_eq_eval_zero]

theorem slice_sub (P Q : K[X][X]) (t : ℕ) :
    slice (P-Q) t = slice P t - slice Q t := by
  rw [slice,map_sub,coeff_sub];rfl

theorem slice_block (f : Fin m → K[X]) (I : Finset (Fin m)) :
    slice (block f I) 0 = ∏ i ∈ I, (X-C ((f i).coeff 0)) := by
  rw [slice_zero,block,Polynomial.map_prod]
  simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,coe_evalRingHom,
    coeff_zero_eq_eval_zero]

theorem slice_positive (h : Positive N f g) (i : Fin m) (ht : t < N) :
    slice (block f univ-block g univ) t = C (-(row f g i).coeff t) := by
  ext j
  rw [slice_coeff,coeff_C]
  split
  · subst j; rw [(h.constant i).coeff ht,coeff_neg]
  exact X_pow_dvd_iff.mp (h j (by omega)) _ ht

theorem slice_mul {F G : K[X][X]} (ht : ∀ j < t, slice F j = 0) :
    slice (F * G) t = slice F t * slice G 0 := by
  rw [slice,map_mul,Disjoint.edge _ _ (X_pow_dvd_iff.mpr ht)]
  rfl

theorem slice_deg [Nontrivial K] (f g : Fin m → K[X]) (hI : 0 < I.card) (t : ℕ) :
    (slice (block f I - block g I) t).natDegree < I.card := by
  have hd (f : Fin m → K[X]) : (block f I).natDegree = I.card := by
    rw [block,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  have hm (f : Fin m → K[X]) : (block f I).Monic :=
    monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  let F := slice (block f I - block g I) t
  by_cases he : F = 0
  · exact lt_of_eq_of_lt (congrArg natDegree he) (by simp [hI])
  rw [natDegree_lt_iff_degree_lt he,degree_lt_iff_coeff_zero]
  intro i hi
  rw [slice_coeff,coeff_sub]
  rcases hi.eq_or_lt with rfl|hi
  · rw [← hd f,(hm f).coeff_natDegree,hd f,← hd g,(hm g).coeff_natDegree,
      sub_self,coeff_zero]
  rw [coeff_eq_zero_of_natDegree_lt ((hd f).trans_lt hi),
    coeff_eq_zero_of_natDegree_lt ((hd g).trans_lt hi),sub_zero,coeff_zero]

end StanleyM3.Disjoint.Plot
