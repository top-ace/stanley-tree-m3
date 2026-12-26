module
public import StanleyM3.Three.Dequad

/-! The two earlier and later residues at a critical step. Their
first mixed moment fixes the sign of the three-factor coefficient. -/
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

def leadD (P : Record q) (D : Deck 3 l h) (i : Fin 3) :=
  P.γ (D.left i) - P.γ (D.right i)

def variation (P : Record q) (e : ℕ) (D : Deck 3 l h) (i : Fin 3) :=
  curves P e D i - curves P e D 0

def xi (P : Record q) (e σ : ℕ) (D : Deck 3 l h) (i : Fin 3) :=
  (variation P e D i).coeff σ

theorem variation_base (P : Record q) (e : ℕ) (D : Deck 3 l h) :
    variation P e D 0 = 0 := sub_self _

theorem xi_base (P : Record q) (e σ : ℕ) (D : Deck 3 l h) :
    xi P e σ D 0 = 0 := by rw [xi,variation_base,coeff_zero]

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem actual (i : Fin 3) : b₀ i=e := (T.critical.2 i).trans T.critical.1.symm

theorem D_lead (i : Fin 3) :
    (pairedDiff D (deriv z) i).coeff e = leadD P D i := by
  have hh := T.old i
  have he := hh.gamma_head T.trail (T.critical.2 i)
  rw [pairedDiff,T.prev hh.left,T.prev hh.right,← neg_sub,coeff_neg,← T.actual i,
    ← he,leadD,neg_sub]

theorem D_low (i : Fin 3) : X^e ∣ pairedDiff D (deriv z) i := by
  rw [← T.actual i];exact (T.old_contact i).1

theorem D_ne (i : Fin 3) : leadD P D i ≠ 0 := by
  rw [← T.D_lead i,← T.actual i];exact (T.old_contact i).2

theorem L_lead (i : Fin 3) : (pairedDiff D P.L i).coeff e = leadD P D i := by
  rw [pairedDiff,coeff_sub,Record.L,Record.L,T.critical.1,
    P.leading T.trail.prior (T.index.left_all _) (T.index.right_all _)]
  rfl

theorem D_total : ∑ i, leadD P D i=0 := by
  have h := X_pow_dvd_iff.mp (T.row.force_slope T.band.prev) e (by have := T.crit_order;omega)
  rw [← paired_sum D,finsetSum_coeff] at h
  simpa only [T.D_lead] using h

theorem L_common (hx : x ∈ l+h) (hy : y ∈ l+h) : Close e (P.L x) (P.L y) := by
  rw [T.critical.1]
  exact (P.current T.trail.prior hx hy).product

theorem S_low (i : Fin 3) : X^σ ∣ variation P e D i :=
  T.first.before _ (T.index.left_all 0) _ (T.index.left_all i)

theorem xi_ne (hi : ι ≠ 0) : xi P e σ D ι ≠ 0 := by
  have J := T.distance_jump (Ne.symm hi)
  rw [T.crit_distance (Ne.symm hi)] at J
  exact J.hit

theorem off_value (J : NewJump P e (D.left 0) (D.right ι) σ)
    (hF : HighCol.At (entries (Icc r a) (D.right ι)-entries (Icc r a) (D.left 0)) σ (p r*F)) :
    clearMarks F = xi P e σ D ι := by
  rw [Frame.difference q J.left J.right] at hF
  rw [T.first_read hF.coeff,T.jump_deriv J,T.same_name]
  rfl

theorem leading_value :
    read z G = leadD P D 0 * xi P e σ D 1 * xi P e σ D 2 := by
  obtain ⟨A,_,hA⟩ := T.off_term T.lower
  obtain ⟨B,_,hB⟩ := T.off_term T.upper
  obtain ⟨F,hF,hz,hc⟩ := T.on_term (T.old 0) (T.index.paired 0)
  have ht : h = D.right 1 ::ₘ D.right 2 ::ₘ D.right 0 ::ₘ 0 := by
    refine D.listR.symm.trans ?_
    rw [Fin.univ_val_map]
    change D.right 0 ::ₘ D.right 1 ::ₘ D.right 2 ::ₘ 0 = _
    rw [Multiset.cons_swap (D.right 0) (D.right 1),Multiset.cons_swap (D.right 0) (D.right 2)]
  have he := (array_three ht hA hB hc).coeff
  rw [T.actual,← T.crit_order,T.row.start.coeff] at he
  have hh : G = -(A*(B*F)) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (MvPolynomial.X_ne_zero r : p r ≠ 0))
    linear_combination -he
  have hd := T.D_lead 0
  rw [pairedDiff,T.prev (T.index.left_all _),T.prev (T.index.right_all _),
    ← neg_sub,coeff_neg,← T.actual 0,← hz] at hd
  rw [hh,read_neg,read_mul,read_mul,map_mul,hF.constant,T.off_value T.lower hA,
    T.off_value T.upper hB,← hd]
  ring

end TripleFrame
end StanleyM3.Three
