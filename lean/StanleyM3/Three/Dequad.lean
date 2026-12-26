module
public import StanleyM3.Three.PairTester

/-! Remove all paired double-mark terms in the second moments.
The distinct-type case and the cancellation case use the same test. -/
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

variable {Y : RTree → Series}

namespace TripleFrame
variable (T : TripleFrame P e r z σ w D b₀ G N)
include T

theorem mixed_paired (hi : i ∈ Icc r a) (hj : j ∈ Icc r a) (ι : Fin 3) :
    Disjoint.mix i j (D.left ι) = Disjoint.mix i j (D.right ι) :=
  (T.on_mixed (T.index.left_all ι) (T.index.right_all ι) (T.index.paired ι) hi hj).symm

theorem old_contact (ι : Fin 3) :
    X^(b₀ ι) ∣ pairedDiff D (deriv z) ι ∧
      (pairedDiff D (deriv z) ι).coeff (b₀ ι) ≠ 0 := by
  have ht := T.old ι
  rw [pairedDiff,T.prev ht.left,T.prev ht.right,← neg_sub,dvd_neg,coeff_neg,neg_ne_zero]
  exact ⟨ht.close,ht.hit⟩

theorem remove_double (hY : Tester P e w r D Y) (hi : i ∈ Icc r a) (hj : j ∈ Icc r a) :
    X^(w+1) ∣ bracket l h (fun x => Disjoint.mix i j x * sourceQ x) := by
  have hm := (T.row.force_three hi hj).1
  rw [paired_equal (T.mixed_paired hi hj)] at hm ⊢
  have ht := T.distance_jump (by decide : (1 : Fin 3) ≠ 2)
  have hz := (T.old 0).bound T.trail
  obtain ⟨ha,hb⟩ := T.paired_tests hY.1 hY.2.1
  obtain ⟨h₀,h₁⟩ := T.old_contact 0
  obtain ⟨h₂,h₃⟩ := T.test_contact hY
  apply eliminate_paired h₀ h₁ _ (paired_unit D (T.row.force_slope T.band.prev))
    (paired_unit D T.row.force_base) hb ha hm h₂ h₃
  · exact (T.mixed_close ht.left ht.right hi hj (T.short 1 2).le ht.close).symm
  exact (q.close_Q (T.index.left_all 0) (T.index.right_all 0)).mono hz

theorem force_pair (hY : Tester P e w r D Y) (hi : i ∈ Icc r a) (hj : j ∈ Icc r a) :
    X^(w+1) ∣ bracket l h (fun x => deriv i x * deriv j x) :=
  (dvd_add_left (T.remove_double hY hi hj)).mp (T.row.force_double hi hj)

theorem dequad (hY : Tester P e w r D Y) :
    Joint l h (w+1) 3 sourceQ (Icc r a) deriv := by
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
    simpa [hz] using T.force_pair hY (hs i (by simp)) (hs j (by simp))
  | _ :: _ :: _ :: _ => simp only [List.length_cons] at hn;omega

theorem critical : Critical P e b₀ := by
  rcases T.choice with hc|hs
  · exact hc
  obtain ⟨L,hL,hc⟩ := T.path_linear
  obtain ⟨Y,hY⟩ := T.test_paired hs
  exact ((T.path_criterion hs hc).impossible T.index (T.dequad hY) hL
    (.slope _ T.band.mem)).elim

theorem crit_order : w = e+2*σ := by rw [T.center,T.critical.2,← T.critical.1]

theorem crit_distance (hne : ι ≠ κ) : distance P e D ι κ = σ := by
  have ht := T.side.1
  rw [T.critical.2,T.crit_order,← T.critical.1] at ht
  have h₀ : distance P e D 1 2 = σ := by omega
  have h₁ := T.distance_first (by decide : (1:Fin 3) ≠ 0)
  have h₂ := T.distance_first (by decide : (2:Fin 3) ≠ 0)
  have h₃ := distance_symm P e D
  fin_cases ι <;> fin_cases κ <;> simp_all only [Fin.zero_eta,Fin.reduceFinMk] <;> grind

end TripleFrame

end StanleyM3.Three

