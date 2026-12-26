module
public import StanleyM3.Many.Translate

@[expose] public section
noncomputable section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w w' : T}
open Moments

variable {α β γ : ℚ}

def localSum (ρ : Fin m → Fin m → ℕ) (i : Fin m) :=
  ∑ j ∈ univ.erase i,ρ i j

theorem den_term (h : ∀ j, i ≠ j → Van (ρ i j) (x i-x j))
    (he : ∀ j, i ≠ j → (x i-x j).coeff (ρ i j) ≠ 0)
    (hd : Term k (y i-z i) α) (ha : α ≠ 0) :
    ∃ t, Term (k+localSum ρ i) (den x (delta y z) i) t ∧ t ≠ 0 := by
  have hh := Term.prod (S:=univ.erase i) (k:=ρ i) (f:=fun j => x i-x j)
    (b:=fun j => (x i-x j).coeff (ρ i j)) (fun j hj => (h j (mem_erase.mp hj).1.symm).term)
  exact ⟨_,hd.mul hh,mul_ne_zero ha (prod_ne_zero_iff.mpr fun j hj =>
    he j (mem_erase.mp hj).1.symm)⟩

def matchedPowers (x y z : Fin m → T) (n : ℕ) :=
  ∀ (a b : T) k, k<m → Van n (power (line x y a b) k-power (line x z a b) k)

structure Locations (x y z : Fin m → T) (ρ : Fin m → Fin m → ℕ) : Prop where
  size : 4 ≤ m
  symmetry : ∀ i j, i ≠ j → ρ i j=ρ j i
  different : ∃ i j, value x i ≠ value x j
  xx : ∀ i j, i ≠ j → Van (ρ i j) (x i-x j)
  sharp : ∀ i j, i ≠ j → (x i-x j).coeff (ρ i j) ≠ 0
  yz : ∀ i j, i ≠ j → Van (ρ i j) (y i-z j)

theorem Locations.grid (q : Locations x y z ρ)
    (hd : Term k (y i-z i) α) (ha : α≠0) (hn : 0<n)
    (hp : matchedPowers x y z (k+localSum ρ i+n)) :
    Grid x y z ρ (k+localSum ρ i) n := by
  have hs (a b w w' : T) := zero_power (hp a b) w w'
  have hl (a b : T) : Van (k+localSum ρ i) ((gap x y z a b).eval (line x y a b i)) := by
    rw [← neg_neg ((gap ..).eval _),← row_eq,row,← mul_prod_erase _ _ (mem_univ i)]
    apply Van.opp
    apply Van.mul (k:=localSum ρ i) (n:=k)
    · rw [factor,sub_self,mul_zero,zero_add]; exact hd.low.left _
    exact Van.prod (k:=ρ i) fun j hj => ((q.xx _ _ (mem_erase.mp hj).1.symm).left _).add
      ((q.yz _ _ (mem_erase.mp hj).1.symm).left _)
  have hv : Projective x y z (k+localSum ρ i) n := by
    refine ⟨fun a b w => ?_,hs⟩
    have h₁ : Van (k+localSum ρ i) ((gap x y z a b).eval w - (gap x y z a b).eval
        (line x y a b i)) := (hs a b w _).down (Nat.le_add_right ..)
    simpa only [sub_add_cancel] using h₁.add (hl a b)
  obtain ⟨t,ht,hne⟩ := den_term (q.xx i) (q.sharp i) hd ha
  exact ⟨hv,q.size,hn,fun h => q.symmetry _ _ h,q.different,fun h => q.xx _ _ h,
    fun h => q.sharp _ _ h,fun h => q.yz _ _ h,
    ((hv.one.node hn i).coeff.symm.trans ht.coeff).trans_ne hne⟩

end StanleyM3.Many
