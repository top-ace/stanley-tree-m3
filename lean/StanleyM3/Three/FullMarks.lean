module
public import StanleyM3.Three.Telescope

/-! Free all positions from zero through b. The paired factor is a
linear form, and both off-diagonal factors supply the current mark. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
open MvPolynomial (pderiv)
open HighCol (At)
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {f : ℚ[X]}

def window (a b : ℕ) := Icc (a-b) a
def tallyMark (a b i : ℕ) := if i ∈ window a b then 1 else 0

theorem earlier_window (a b : ℕ) : Earlier a b (window a b) :=
  ⟨mem_Icc.mpr ⟨le_rfl,Nat.sub_le ..⟩,fun _ hi => mem_Icc.mp hi⟩

theorem in_window (ha : 2*b < a) (hi : i ≤ b) : a-i ∈ window a b :=
  mem_Icc.mpr ⟨by omega,Nat.sub_le ..⟩

theorem all_tall (ha : 2*b < a) (hb : 0 < b) : Tall a (window a b) (tallyMark a b) := by
  refine ⟨((earlier_window a b).tall ha hb).tall,fun i hi => by simp [tallyMark,hi],?_,?_⟩
  · rw [tallyMark,ite_eq_right (by rw [window,mem_Icc];omega)]
  rw [tallyMark,ite_eq_right (by rw [window,mem_Icc];omega)]

def linearMarks (a b n : ℕ) (g : ℕ → ℚ[X]) :=
  ∑ i ∈ window a b, StanleyM3.p i * stamp n (g (a-i))

theorem marks_positive (a b n : ℕ) (g : ℕ → ℚ[X]) :
    High (tallyMark a b) 1 (linearMarks a b n g) := by
  rw [High,linearMarks,map_sum]
  apply dvd_sum
  intro i hi
  rw [map_mul,cost_p,tallyMark,ite_eq_left hi]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem Source.paired_factor (s₀ : Source p x y j d n f) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    At (entries (window a p.b) x - entries (window a p.b) y) n
      (linearMarks a p.b n (swing x j n f)) := by
  have ha := p.half
  have hh : (wt (x.Q-y.Q)).natDegree ≤ a := by
    rw [map_sub]
    exact (natDegree_sub_le ..).trans (max_le ((bounds _).1.trans_eq (q.maximal _ hx))
      ((bounds _).1.trans_eq (q.maximal _ hy)))
  have h₀ : X^k ∣ Disjoint.base encode (x.Q-y.Q) := base_agree _
    (q.failure.prefix.qagree q.toPair (by have := q.half;omega) hx hy)
  have ht (i) (hi : i ∈ window a p.b) :
      X^n ∣ geom (pderiv i (x.Q-y.Q)) ∧
      (geom (pderiv i (x.Q-y.Q))).coeff n = swing x j n f (a-i) := by
    have hv := mem_Icc.mp hi
    have he := s₀.delta hx hy (b := a-i) (by omega)
    rw [markAt,markAt,E_eq (q.maximal _ hx),E_eq (q.maximal _ hy),Nat.sub_sub_self hv.2] at he
    rw [map_sub,map_sub,coeff_sub];exact he
  rw [entries,HighCol.scaled,HighCol.scaled,← map_sub,tailQ,tailQ,q.maximal _ hx,
    q.maximal _ hy,sub_sub_sub_cancel_right,free_linear (all_tall ha p.b_pos).tall hh]
  constructor
  · exact dvd_add (mono_dvd h₀ s₀.n_lt.le)
      (dvd_sum fun i hi => dvd_mul_of_dvd_right (encode_order (ht i hi).1) _)
  rw [coeff_add,X_pow_dvd_iff.mp h₀ _ s₀.n_lt,zero_add,finsetSum_coeff,linearMarks]
  apply sum_congr rfl
  intro i hi
  rw [coeff_C_mul,encoded_layer,(ht _ hi).2]
  rfl

end StanleyM3.Three

