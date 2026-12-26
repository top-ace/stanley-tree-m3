module
public import StanleyM3.Three.CriticalHead

/-! Linear moments at the critical first step. In the short range
double marks are removed by the paired test. Outside it every double
mark already has a common value. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}
variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}
variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}
open Finset
open Obstruction (skipCost skipCost_coeff)

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem lone_room (hz : read z (N 0) ≠ 0) : 4*k+e+s+1 ≤ a+2*σ := by
  have := Frame.on_lone T.row T.coeffs hz
  have := T.crit_order
  have := T.newSize
  have := T.oldSize
  have := T.room.outer
  have := T.initial
  omega

theorem shifted_short (hz : read z (N 0)=0) : w < 2*e := by
  have := (T.row.shifted_limit hz).2
  have := T.newSize
  have := T.oldSize
  have := T.room.outer
  have := T.initial
  have := q.narrow
  omega

theorem lone_common (hz : read z (N 0) ≠ 0) : a<2*r+σ := by
  have := T.lone_room hz
  have := T.newSize
  have := T.room.outer
  have := T.initial
  have := T.first.high
  have := T.next.bounded
  have := T.trail.geo_lt
  omega

theorem slope_pair (hi : i ∈ Icc r a) (hj : j ∈ Icc r a) :
    X^(w+1) ∣ bracket l h (fun x => deriv i x * deriv j x) := by
  by_cases hz : read z (N 0) = 0
  · exact T.force_pair (T.test_critical T.critical (by rw [← T.critical.1];exact T.shifted_short hz))
      hi hj
  have hm := T.lone_common hz
  have hn := T.first.high
  have hs := T.first.pos
  have hw := mem_Icc.mp hi
  have hv := mem_Icc.mp hj
  have hc (y) (hy : y ∈ l+h) : Disjoint.mix i j y = Disjoint.mix i j (D.left 0) :=
    T.mixed_equal (T.index.left_all 0) hy hi hj (by omega : σ≤e)
      (T.first.before _ (T.index.left_all 0) _ hy) (by omega)
  refine (dvd_add_left ?_).mp (T.row.force_double hi hj)
  rw [bracket_eq (g := fun y => Disjoint.mix i j (D.left 0)*sourceQ y)
    (fun y hy => by rw [hc y hy]),bracket_mul]
  exact dvd_mul_of_dvd_right T.row.force_base _

theorem moments : Joint l h (w+1) 3 sourceQ (Icc r a) deriv := by
  intro js hs n hn
  match js with
  | [] =>
    simp only [List.length_nil] at hn
    have : n ≤ 2 := by omega
    interval_cases n
    · simp [constant_bracket q]
    · simpa using T.row.force_base
    simpa only [sq,List.map_nil,List.prod_nil,one_mul] using T.row.force_square
  | [i] =>
    simp only [List.length_cons,List.length_nil] at hn
    have : n ≤ 1 := by omega
    interval_cases n
    · simpa using T.row.force_slope (hs i (by simp))
    simpa using T.row.force_single (hs i (by simp))
  | [i,j] =>
    simp only [List.length_cons,List.length_nil] at hn
    have hz : n=0 := by omega
    simpa [hz] using T.slope_pair (hs i (by simp)) (hs j (by simp))
  | _ :: _ :: _ :: _ => simp only [List.length_cons] at hn;omega

theorem square {Y : RTree → Series} (hY : SpanMarks r a l h Y) :
    X^(w+1) ∣ bracket l h (fun x => (Y x)^2) :=
  T.moments.power hY (by decide : 2<3)

theorem joint {Y V : RTree → Series} (hY : SpanMarks r a l h Y) (hV : SpanMarks r a l h V) :
    X^(w+1) ∣ bracket l h (fun x => Y x * V x) := by
  have ht := T.moments.moment.list [Y,V] (by simp [hY,hV]) (by decide : 2<3)
  exact Ideal.mem_span_singleton.mp (by simpa using ht)

theorem earlier_agree (hx : x ∈ l+h) (hy : y ∈ l+h) : Close e (deriv z x) (deriv z y) := by
  rw [T.prev hx,T.prev hy,T.critical.1]
  exact P.slope_agree T.trail hx hy

theorem head_change (hx : x ∈ l+h) (hy : y ∈ l+h) :
    (deriv z x-deriv z y).coeff e = P.γ x-P.γ y := by
  rw [T.prev hx,T.prev hy,T.critical.1,
    (P.slope_difference T.trail hx hy).coeff P.geo_lt,Record.L,Record.L,coeff_sub,
    P.leading T.trail.prior hx hy]

theorem leading_B (i : Fin 3) :
    Close σ (deriv r (D.left i)) (deriv r (D.left 0)) ∧
    (deriv r (D.left i)-deriv r (D.left 0)).coeff σ = xi P e σ D i := by
  have hu := T.first.high
  have hl := T.index.left_all
  refine ⟨T.derivative_of_close (hl 0) (hl i) (by omega : σ≤e) (T.first.before _ (hl 0) _ (hl i)),?_⟩
  rw [T.subsequent (hl i),T.subsequent (hl 0),
    (B_difference T.trail T.room T.next.bounded (hl 0) (hl i)).coeff (by omega : σ < e),
    left_edge _ _ (T.first.before _ (hl 0) _ (hl i)),Record.L,path_zero,one_mul]
  rfl

end TripleFrame

theorem coeff_cross {K : Type} [CommRing K] {f g : K[X]} (hf : X^i ∣ f) (hg : X^j ∣ g) :
    (f*g).coeff (i+j) = f.coeff i*g.coeff j := by
  obtain ⟨f,rfl⟩ := hf
  obtain ⟨g,rfl⟩ := hg
  rw [mul_mul_mul_comm,← pow_add,coeff_X_pow_mul',coeff_X_pow_mul',coeff_X_pow_mul',
    ite_eq_left le_rfl,ite_eq_left le_rfl,ite_eq_left le_rfl,Nat.sub_self,Nat.sub_self,
    Nat.sub_self,Obstruction.mul_0]

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem orthogonal : ∑ i, xi P e σ D i * leadD P D i = 0 := by
  have ht := T.crit_order
  have hs := T.first.high
  have he : σ+e+1 ≤ w+1 := by omega
  have h₁ := (paired_unit D (T.row.force_slope T.band.prev)).short he
  have h₂ := paired_short (D:=D) (U:=deriv z (D.left 0))
    (mono_dvd (T.row.force_slope T.band.mem) he)
    (fun i => T.earlier_agree (T.index.right_all i) (T.index.left_all 0))
    (fun i => mono_dvd (T.critical_cancel T.critical i) (by rw [← T.critical.1];omega))
    (mono_dvd (T.row.force_old T.band.mem) he)
  have hh := X_pow_dvd_iff.mp (h₂.minus (h₁.constant (deriv r (D.left 0)))) (σ+e) (by omega)
  rw [finsetSum_coeff] at hh
  have hm (i) := coeff_cross (T.leading_B i).1 (T.D_low i)
  simpa only [leftVals,hm,fun i => (T.leading_B i).2,T.D_lead] using hh

theorem second_value : ∑ i, (xi P e σ D i)^2 * leadD P D i = read z G := by
  have he := T.orthogonal
  have hh := T.D_total
  rw [Fin.sum_univ_three,xi_base] at he
  rw [Fin.sum_univ_three] at hh
  rw [Fin.sum_univ_three,xi_base,T.leading_value]
  linear_combination (xi P e σ D 1 + xi P e σ D 2) * he -
    (xi P e σ D 1 * xi P e σ D 2) * hh

theorem old_square (hw : 2*e ≤ w) :
    bracket l h (fun x => P.γ x ^ 2) = 0 := by
  let x := D.left 0
  have hx := T.index.left_all 0
  let f y := deriv z y-deriv z x
  have hf : SpanMarks r a l h f := (Generated.slope _ T.band.prev).sub (Generated.const _)
  have he (y) (hy : y ∈ l+h) :
      (f y ^ 2).coeff (e+e) = (P.γ y-P.γ x)^2 := by
    rw [sq,coeff_cross (T.earlier_agree hy hx) (T.earlier_agree hy hx),
      T.head_change hy hx,sq]
  have ht := X_pow_dvd_iff.mp (T.square hf) (e+e) (by omega)
  rw [bracket_coeff,bracket_eq he] at ht
  have hu := T.D_total
  rw [← paired_sum D] at ht ⊢
  simp only [pairedDiff] at ht ⊢
  have hh (i) : (P.γ (D.left i)-P.γ x)^2-(P.γ (D.right i)-P.γ x)^2 =
      P.γ (D.left i)^2-P.γ (D.right i)^2 - (2*P.γ x)*leadD P D i := by unfold leadD;ring
  simpa only [hh,sum_sub_distrib,← mul_sum,hu,mul_zero,sub_zero] using ht

end TripleFrame

end StanleyM3.Three
