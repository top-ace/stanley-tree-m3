module
public import StanleyM3.Obstruction.SecondForm

/-! The forced identities at the genuine root, and their obstruction
for every paired array with a common affine last column. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Obstruction
open Polynomial Finset RTree
variable {g : Candidates} {β δ lam : ℚ} {u : g.Run g.finalCost}

theorem half_two : sc (1/2) * 2 = 1 := by
  have hh : (2:R) = sc 2 := (map_ofNat _ _).symm
  rw [hh]
  norm_num [sc,← map_mul]

namespace Leading
variable (h : Leading u 1 β)
include h

theorem final_row (σ : Bool) (i j : Fin g.m) :
    sc (g.b j-g.b i) * u.Tdot =
      (u.J 1 i 1 - u.J 1 j 1) * line u.w β ^ (g.n+1) -
      u.J 1 i 0 * (u.D σ j 2 - u.D σ i 2) * line u.w β ^ g.n := by
  have he := (u.F_increment σ σ i j (h.dvd ..)).coeff
  rw [coeff_sub,h.first,h.next_one,h.next_one,← h.J_eq i j,pow_succ _ (g.n+1),
    pow_succ _ g.n] at he
  apply mul_right_cancel₀ (line_ne u.w β)
  rw [pow_succ _ g.n]
  linear_combination -he

theorem averaged (i j : Fin g.m) :
    sc (g.b j-g.b i) * u.Tdot =
      (u.J 1 i 1 - u.J 1 j 1) * line u.w β ^ (g.n+1) -
      u.J 1 i 0 * (u.avg j 2 - u.avg i 2) * line u.w β ^ g.n := by
  have h₁ := h.final_row false i j
  have h₂ := h.final_row true i j
  have he := congrArg (fun x : R => sc (1/2)*x) (congrArg₂ (· + ·) h₁ h₂)
  simp only [← two_mul,← mul_assoc (sc (1/2)) 2,half_two,one_mul] at he
  rw [he,Candidates.Run.avg,Candidates.Run.avg]
  linear_combination ((u.J 1 i 1 - u.J 1 j 1) * line u.w β ^ (g.n+1)) * half_two

theorem final_deriv (i j : Fin g.m) (hji : g.b j ≠ g.b i)
    (hc : sc ((g.b j-g.b i)⁻¹) * (u.avg j 2 - u.avg i 2) = quadratic u.w β δ lam) :
    u.Tdot = sc ((g.b j-g.b i)⁻¹) * (u.J 1 i 1-u.J 1 j 1) * line u.w β ^ (g.n+1) -
        u.J 1 i 0 * quadratic u.w β δ lam * line u.w β ^ g.n := by
  have he := congrArg (fun x : R => sc ((g.b j-g.b i)⁻¹) * x) (h.averaged i j)
  have hi : sc ((g.b j-g.b i)⁻¹) * sc (g.b j-g.b i) = 1 := by
    simp only [sc,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr hji),map_one]
  simp only [← mul_assoc (sc ((g.b j-g.b i)⁻¹)) (sc _),hi,one_mul] at he
  rw [he,← hc]
  ring

end Leading

theorem Aligned.forced (h : Aligned g β) (u : g.Run g.finalCost) :
    ∃ δ lam J E, Forced u.w g.finalCost (u.q 1) β δ lam u.output J E := by
  let i := g.first
  let j := g.second
  have hji : g.b j ≠ g.b i := g.distinct.symm
  obtain ⟨δ,lam,hc⟩ := h.correction u i j hji
  have hs := h.final u
  refine ⟨δ,lam,u.J 1 i 0,sc ((g.b j-g.b i)⁻¹) * (u.J 1 i 1 - u.J 1 j 1),?_,h.ne,
    hs.J_ne i,u.J_block ..,((u.J_block 1 i 1).sub (u.J_block 1 j 1)).scale _,
    u.J_grade 1 i 0,((u.J_grade 1 i 1).sub (u.J_grade 1 j 1)).scale _,hs.J_range i,?_,?_⟩
  · have he := hs.q_eq
    rw [one_mul] at he
    rw [show u.q 1 + (u.w.n + 2) = u.t from he]
    exact u.signal g.final_direction.k g.final_direction.r
  · rw [u.factor_eq]
    exact (hs.raw i).2.symm
  rw [u.factor_eq]
  exact hs.final_deriv i j hji hc

theorem Aligned.impossible (h : Aligned g β) : False := by
  obtain ⟨u⟩ := g.run g.final_free
  obtain ⟨_,_,_,_,hh⟩ := h.forced u
  exact hh.impossible (h.pack u)

end StanleyM3.Obstruction
