module
public import StanleyM3.GeoRows.Path

/-! The original paired minor can be applied at every earlier position.
After canceling the common path contribution, its triangular convolution
recovers the same minor for each omitted coefficient. -/
@[expose] public section
noncomputable section
namespace StanleyM3.GeoRows
open Polynomial Finset RTree M3 StanleyM3.Path Many
open StanleyM3.Disjoint (Series geom geom_sub geom_plug geom_zero geom_layer geom_close markAt)
open Cross (Mismatch underneath orders)
open scoped Classical
variable {a m s c k w H d e δ n : ℕ} {l h v v' : Multiset RTree}
variable {x y W : Fin m → RTree} {P : Fin m → List RTree} {ξ : ℚ}
variable {i j : Fin m}

open StanleyM3.Disjoint.Conv (kernel kernel_zero)

variable {S : Type} [CommRing S] [IsDomain S]

theorem cancel_kernel (φ : T →+* S) (hx : φ X ≠ 0) (k : ℕ)
    (K : ℕ → T) (hk : K 0 = 1) (A B : T) (L M : S)
    (h : ∀ j<δ,
      φ (∑ r ∈ range (j+1), K (j-r)*X^(k+r)*C (A.coeff (k+r))) * M =
      φ (∑ r ∈ range (j+1), K (j-r)*X^(k+r)*C (B.coeff (k+r))) * L)
    (hn : n<δ) :
    φ (C (A.coeff (k+n))) * M = φ (C (B.coeff (k+n))) * L := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he := sub_eq_zero.mpr (h n hn)
    simp only [map_sum,sum_mul,map_mul,map_pow,mul_assoc,← sum_sub_distrib,← mul_sub] at he
    rw [sum_range_succ,sum_eq_zero (fun i hi => by
      rw [ih i (mem_range.mp hi) ((mem_range.mp hi).trans hn),sub_self,mul_zero,mul_zero]),
      zero_add,Nat.sub_self,hk,map_one,one_mul] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hx))

variable (q : Mismatch a m s c k w H k d e δ l h v v' x y W P)
include q

theorem earlier_paired (hn : n<δ) : Cross.PairedMark a k (a-(k+n)) x y := by
  have hd : H-e=0 := by
    rcases q.history with hh|hh
    · omega
    have := q.height;omega
  rw [← Nat.sub_sub]
  rcases n.eq_zero_or_pos with h₀|h₀
  · subst n
    rw [Nat.sub_zero]
    exact ⟨hd ▸ q.paid,q.slope_pair⟩
  have hr := q.reaches.smaller_reach h₀ hn.le
  have hp : Cross.Known l h k n := fun _ hx _ hy => (q.prior _ hx _ hy).mono (by omega)
  exact ⟨hd ▸ hr.control hp,fun i => hr.matched_eq i (hp _ (q.left_mem i) _ (q.right_mem i))
    ((Nat.add_lt_add_left hn _).trans_le (q.limit i))⟩

theorem paired_minor (ξ : ℚ) (b t i : Fin m) (hn : n<δ) :
    (Erow (fun _ => ξ) (a-(k+n)) x i-Erow (fun _ => ξ) (a-(k+n)) x b) *
      (Erow (fun _ => ξ) (a-k) x t-Erow (fun _ => ξ) (a-k) x b) =
    (Erow (fun _ => ξ) (a-(k+n)) x t-Erow (fun _ => ξ) (a-(k+n)) x b) *
      (Erow (fun _ => ξ) (a-k) x i-Erow (fun _ => ξ) (a-k) x b) := by
  have hh := hn.trans_le (q.short.trans q.reduced)
  have he := (earlier_paired q hn).exact_minor q.toOpening (by omega) b t i
  rw [Cross.triangle,sub_eq_zero] at he
  simpa only [map_mul,map_sub,Erow,Cross.col,Cross.top] using congrArg (readAt (fun _ => ξ)) he

theorem mapped_minor (ξ : ℚ) (b t i : Fin m) (φ : T →+* S) (hx : φ X ≠ 0)
    (hz : φ (pointAt (fun _ => ξ) x k i-pointAt (fun _ => ξ) x k b) *
        φ (Erow (fun _ => ξ) (a-k) x t-Erow (fun _ => ξ) (a-k) x b) =
      φ (pointAt (fun _ => ξ) x k t-pointAt (fun _ => ξ) x k b) *
        φ (Erow (fun _ => ξ) (a-k) x i-Erow (fun _ => ξ) (a-k) x b))
    (hn : n<δ) :
    φ (C ((Arow (fun _ => ξ) x i-Arow (fun _ => ξ) x b).coeff (k+n))) *
      φ (Erow (fun _ => ξ) (a-k) x t-Erow (fun _ => ξ) (a-k) x b) =
    φ (C ((Arow (fun _ => ξ) x t-Arow (fun _ => ξ) x b).coeff (k+n))) *
      φ (Erow (fun _ => ξ) (a-k) x i-Erow (fun _ => ξ) (a-k) x b) := by
  refine cancel_kernel φ hx k (fun r => atXi ξ (PowerSeries.coeff r (kernel (P b))))
    (by rw [kernel_zero,map_one]) _ _ _ _ ?_ hn
  intro r hr
  have he := paired_minor q ξ b t i hr
  rw [row_formula q ξ b i hr,row_formula q ξ b t hr] at he
  have hv := congrArg φ he
  rw [map_mul,map_mul,map_add,map_add,map_mul φ (_-_) (atXi ξ _),
    map_mul φ (_-_) (atXi ξ _)] at hv
  linear_combination hv - φ (atXi ξ (markAt (lower (x b) k) r)) * hz

end StanleyM3.GeoRows
