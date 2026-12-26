module
public import StanleyM3.Pairing.AffineLabels

/-! Shifted weight convolution and the two endpoint terms. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {f g : RTree → R}

namespace Deck
variable (D : Deck m l h)

theorem convolve (hf : ∀ x ∈ l+h, Agree i (f x) 0)
    (hg : ∀ x ∈ l+h, Agree j (g x) 0) (n : ℕ) :
    D.level (fun x => f x*g x) (i+j+n) =
      ∑ t ∈ range (n+1), D.level f (i+t) * D.level g (j+(n-t)) := by
  rw [level_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hs : Ico i (i+n+1) ⊆ range (i+j+n+1) := by
    intro t ht
    have := mem_Ico.mp ht
    rw [mem_range]; omega
  rw [← sum_subset hs,Finset.sum_Ico_eq_sum_range,show i+n+1-i=n+1 by omega]
  · apply sum_congr rfl
    intro t ht
    have := mem_range.mp ht
    rw [show i+j+n-(i+t)=j+(n-t) by omega]
  intro t ht hn
  have := mem_range.mp ht
  rw [mem_Ico] at hn
  by_cases he : t < i
  · rw [D.level_low hf he,zero_mul]
  rw [D.level_low hg (by omega),mul_zero]

theorem endpoints (hf : ∀ x ∈ l+h, Agree i (f x) 0)
    (hg : ∀ x ∈ l+h, Agree j (g x) 0) (hn : 0 < n) :
    D.level (fun x => f x*g x) (i+j+n) =
      (D.level f i * D.level g (j+n) +
        ∑ t ∈ Ico 1 n, D.level f (i+t) * D.level g (j+(n-t))) +
          D.level f (i+n)*D.level g j := by
  rw [D.convolve hf hg,sum_range_succ,sum_range_eq_add_Ico _ hn,
    Nat.add_zero,Nat.sub_zero,Nat.sub_self,Nat.add_zero]

theorem level_agree (hf : ∀ x ∈ l+h, Agree n (f x) 0) (g : RTree → R)
    (hi : i < n) : D.level (fun x => f x*g x) i = 0 :=
  D.level_low (n := n) (fun x hx => by
    simpa using (hf x hx).mul (Agree.refl n (g x))) hi

theorem level_scalar (A : R) (f : RTree → R) (i : ℕ) :
    D.level (fun x => A*f x) i =
      ∑ p ∈ antidiagonal i, emb (layer A p.1) • D.level f p.2 := by
  rw [D.level_mul (fun _ => A)]
  apply sum_congr rfl
  intro p _
  rw [show D.level (fun _ => A) p.1 = emb (layer A p.1) • (1:Vec Fr m) from
    D.col_const _,smul_mul_assoc,one_mul]

theorem level_C (f : RTree → R) (n i : ℕ) :
    D.level (fun x => complete n (f x)) i =
      if i = n then ∑ k ∈ range n, emb (p (n-k)) • D.level f k else 0 := by
  funext j
  rw [level,col_apply,layer,complete_pure,coeff_C_mul_X_pow]
  split
  · rw [complete,map_sum,Finset.sum_apply]
    apply sum_congr rfl
    intro k _
    rw [level,Pi.smul_apply,col_apply,map_mul,smul_eq_mul]
  rw [map_zero]; rfl

end Deck

end StanleyM3.Pairing

