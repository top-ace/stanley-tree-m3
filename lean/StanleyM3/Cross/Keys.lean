module
public import StanleyM3.Cross.Shape

/-! Every integral divisor common to all coordinates of a nontrivial
profile difference has pure coefficient ±1. The normalization from HFT
is tested in prime characteristic to remove any integer content. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open HFT.IntegralTree (Z key embed injective factor_normal point key_embed separated_pieces)
open HFT.Profiles (entries distinguish entries_pure divisor recover)
variable {x y : RTree} {A B : Z} {v : Bool} {i : ℕ}

theorem key_unit (hne : x ≠ y) (ho : x.order = y.order)
    (hh : ∀ i, 1 ≤ i → i < x.order → A ∣ entries v x i - entries v y i) :
    key A = 1 ∨ key A = -1 := by
  obtain ⟨j,hj,hj',hd⟩ := distinguish v hne ho
  have hg : Pure j (embed (entries v x j - entries v y j)) := by
    rw [map_sub,Pure,map_sub,entries_pure,entries_pure,map_sub,sub_mul]
  have hn := (map_ne_zero_iff embed injective).mpr (sub_ne_zero.mpr hd)
  obtain ⟨a,G,he,hk⟩ := factor_normal hne ho hg hn (map_dvd embed (hh j hj hj')) (divisor v ho hh)
  have ha : (key A:ℚ) = a := by
    rw [← key_embed,he,map_mul,key_embed,hk,Int.cast_one,mul_one]
    simp [point,HFT.cut]
  have e : A = MvPolynomial.C (key A) * G := by
    apply injective
    rw [he,map_mul,show embed (MvPolynomial.C (key A)) = MvPolynomial.C a by
      rw [embed,MvPolynomial.map_C]; exact congrArg MvPolynomial.C ha]
  by_contra! hs
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show (key A).natAbs ≠ 1 by omega)
  let : Fact p.Prime := ⟨hp⟩
  let φ := HFT.IntegralTree.rho (ZMod p)
  have h₀ : φ A = 0 := by
    have hz : (key A : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by
        have h₁ := Int.natCast_dvd_natCast.mpr hpd
        rwa [Int.natCast_natAbs,dvd_abs] at h₁)
    rw [e,map_mul,show φ (MvPolynomial.C (key A)) = 0 by
      unfold φ
      rw [HFT.IntegralTree.rho,MvPolynomial.eval₂Hom_C]
      simpa using congrArg (C : ZMod p →+* (ZMod p)[X]) hz,zero_mul]
  apply hne
  apply separated_pieces (ZMod p) ho
  apply recover φ v ho
  intro i hi hi'
  rw [← sub_eq_zero,← map_sub]
  obtain ⟨B,hB⟩ := hh i hi hi'
  rw [hB,map_mul,h₀,zero_mul]

theorem key_nonzero (hne : x ≠ y) (ho : x.order = y.order)
    {g : R} (hg : Pure i g) (hn : g ≠ 0) (hd : embed A ∣ g)
    (hf : embed A ∣ x.P-y.P) : key A ≠ 0 := by
  obtain ⟨a,G,he,hk⟩ := factor_normal hne ho hg hn hd hf
  have ha : (key A:ℚ) = a := by
    rw [← key_embed,he,map_mul,key_embed,hk,Int.cast_one,mul_one]
    simp [point,HFT.cut]
  intro hh
  rw [← ha,hh,Int.cast_zero,map_zero,zero_mul] at he
  rw [he] at hd
  exact hn (zero_dvd_iff.mp hd)

end StanleyM3.Cross
