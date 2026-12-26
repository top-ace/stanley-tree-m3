module
public import StanleyM3.HighCol.CountPair
public import StanleyM3.Moments.PolygonPowers

/-! A count column taking at most two values is constant. Otherwise an
affine law would inject at least three nodes into two values, or the
squares of all interpolation weights would be equal. -/
@[expose] public section
noncomputable section
namespace StanleyM3.HighCol
open Polynomial RTree StanleyM3.Path
open M3 (Comparison Common)
variable {a m s c k r j : ℕ} {l h u v : Multiset RTree} {x y : Fin m → RTree}

theorem not_two_injective {z : Fin m → ℚ} {A B : ℚ} (hm : 3 ≤ m)
    (h : ∀ i, z i = A ∨ z i = B) : ¬Function.Injective z := by
  intro hi
  let f (i : Fin m) := decide (z i = A)
  have hf : Function.Injective f := by
    intro i j he
    apply hi
    have hh : z i = A ↔ z j = A := by simpa [f] using he
    rcases h i with he | he
    · exact he.trans (hh.mp he).symm
    rcases h j with he' | he'
    · exact (hh.mpr he').trans he'.symm
    exact he.trans he'.symm
  have := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin, Fintype.card_bool] at this
  omega

theorem binary_affine {b u v : Fin m → ℚ} {A B C β γ : ℚ} (hm : 3 ≤ m)
    (hb : Function.Injective b) (hu : ∀ i, u i = A ∨ u i = B) (hv : ∀ i, v i = A ∨ v i = B)
    (he : ∀ i, u i = C + β*b i + γ*Moments.alpha b i ∧
      v i = C + β*b i - γ*Moments.alpha b i) :
    ∀ i, u i = C ∧ v i = C := by
  by_cases hg : γ = 0
  · subst γ
    have ht : β = 0 := by
      by_contra hn
      apply not_two_injective hm hu
      intro i j hij
      rw [(he i).1, (he j).1, zero_mul, zero_mul, add_zero, add_zero, add_right_inj] at hij
      exact hb (mul_left_cancel₀ hn hij)
    intro i
    simp [(he i).1, (he i).2, ht]
  have h₂ : 2*γ ≠ 0 := mul_ne_zero two_ne_zero hg
  have hc (i : Fin m) : u i - v i = 2*γ * Moments.alpha b i := by
    rw [(he i).1, (he i).2]
    ring
  have heq (i : Fin m) :
      (Polynomial.C (((A-B)/(2*γ))^2)).eval (b i) = (Moments.alpha b i)^2 := by
    have hd : u i ≠ v i := sub_ne_zero.mp ((hc i).trans_ne
      (mul_ne_zero h₂ (Moments.alpha_ne hb i)))
    have hratio : Moments.alpha b i = (u i - v i) / (2*γ) := by
      rw [eq_div_iff h₂, mul_comm, hc]
    rw [eval_C, hratio]
    rcases hu i with ha | ha <;> rcases hv i with hb | hb
    · exact (hd (ha.trans hb.symm)).elim
    · rw [ha, hb]
    · rw [ha, hb, ← neg_sub A B, neg_div, neg_sq]
    exact (hd (ha.trans hb.symm)).elim
  exact False.elim ((Moments.quadratic_nonzero hm hb (by simp) heq) (by rw [coeff_C, ite_eq_right (by decide)]))

theorem Listing.exists_left {z : RTree} (p : Listing (label k) l h x y) (hz : z ∈ l) :
    ∃ i, x i = z := by
  rw [← p.left] at hz
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hz
  exact ⟨i, hi⟩

theorem Paired.two_values (p : Paired k l h x y) (hm : 3 ≤ m) {A B : ℚ}
    (hh : ∀ z ∈ l+h, (number z j : ℚ) = A ∨ (number z j : ℚ) = B) :
    Common (l+h) (label j) := by
  obtain ⟨C, β, γ, he, _⟩ := p.affine j
  have hs := binary_affine hm p.counts_injective
    (u := counts x j) (v := counts y j)
    (fun i => hh _ (Multiset.mem_add.mpr (.inl (p.mem_left i))))
    (fun i => hh _ (Multiset.mem_add.mpr (.inr (p.mem_right i)))) he
  have hc (z : RTree) (hz : z ∈ l+h) : (label j z : ℚ) = C := by
    rcases Multiset.mem_add.mp hz with hl | hr
    · obtain ⟨i, rfl⟩ := p.exists_left hl
      exact (hs i).1
    obtain ⟨i, rfl⟩ := p.swap.exists_left hr
    exact (hs i).2
  exact fun z hz t ht => Nat.cast_injective ((hc z hz).trans (hc t ht).symm)

theorem Endpoints.half_last (he : Endpoints a k r (l+h)) (q : Comparison a m s c l h u v) :
    2*r < a := by
  by_contra! hn
  obtain ⟨x, y, p⟩ := countpair q he.toLeast
  apply he.varying (p.two_values q.three (A := 0) (B := 1) ?_)
  intro z hz
  have ht := at_most_one ((q.maximal z hz).trans_le hn)
  rcases (show number z r = 0 ∨ number z r = 1 by omega) with h0 | h1
  · exact .inl (by rw [h0, Nat.cast_zero])
  exact .inr (by rw [h1, Nat.cast_one])

end StanleyM3.HighCol
