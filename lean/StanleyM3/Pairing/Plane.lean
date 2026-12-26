module
public import StanleyM3.Pairing.PlaneRank

/-! The plane interpolation lemma for m=3,4. Tests by monomials span
all polynomial tests of the prescribed total degree. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Module Submodule
variable {K : Type} [Field K] {m i j n d b : ℕ}

variable {x y u v : Vec K m}
variable [Algebra ℚ K]

theorem plane_dual (hm : 3 ≤ m) (hs : m ≤ 4) (ha : Apart x)
    (hv : Vanish x y (m-1)) (hn : y ∉ affineLine x) :
    affinePlane x y = (form K m).orthogonal (tests x y (m-2)) := by
  apply Submodule.eq_of_le_of_finrank_le
  · intro z hz
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro w hw
    exact hv.pair hw (plane_tests _ _ hz) (by omega)
  rw [LinearMap.BilinForm.finrank_orthogonal (form_nondegenerate _ _),vec_size]
  have he := plane_size (by omega) ha hn
  rcases (show m=3 ∨ m=4 by omega) with h3|h4
  · have hle : affinePlane x y ≤ tests x y (m-2) :=
      (plane_tests _ _).trans (tests_mono (by omega) _ _)
    have := Submodule.finrank_mono hle
    omega
  have hq := quadratic_rank h4 ha (hv.small (by omega : 3 ≤ m-1)) hn
  rw [show m-2=2 by omega]
  omega

theorem plane_criterion (hm : 3 ≤ m) (hs : m ≤ 4) (ha : Apart x)
    (hv : Vanish x y (m-1)) (hn : y ∉ affineLine x) (v : Vec K m) :
    v ∈ affinePlane x y ↔
      ∀ i j, i+j ≤ m-2 → contrast K m (x^i*y^j*v) = 0 := by
  rw [plane_dual hm hs ha hv hn,ortho_tests]

omit [Algebra ℚ K] in
theorem test_congr {r s : Slot m} (hx : x r = x s) (hy : y r = y s)
    (hu : u ∈ tests x y d) : u r = u s := by
  induction hu using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,j,_,rfl⟩ := hz
    simp only [Pi.mul_apply,Pi.pow_apply,hx,hy]
  | zero => rfl
  | add a b _ _ ha hb => rw [Pi.add_apply,Pi.add_apply,ha,hb]
  | smul c z _ hz => rw [Pi.smul_apply,Pi.smul_apply,hz]

theorem plane_distinct (hm : 3 ≤ m) (hs : m ≤ 4) (ha : Apart x)
    (hv : Vanish x y (m-1)) (hn : y ∉ affineLine x) :
    Function.Injective (fun i => (x i,y i)) := by
  intro i j he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change x i = x j at hx
  change y i = y j at hy
  let f : Vec K m := Pi.single i 1 - Pi.single j 1
  have hf : f ∈ affinePlane x y := by
    rw [plane_dual hm hs ha hv hn,LinearMap.BilinForm.mem_orthogonal_iff]
    intro z hz
    have he := test_congr hx hy hz
    unfold f
    rw [map_sub,sub_eq_zero]
    cases i with
    | inl i =>
      cases j with
      | inl j => rw [form_left,form_left,he]
      | inr j => exact (ha _ _ hx).elim
    | inr i =>
      cases j with
      | inl j => exact (ha _ _ hx.symm).elim
      | inr j => rw [form_right,form_right,he]
  by_contra hne
  have eq := test_congr hx hy (plane_tests _ _ hf)
  simp only [f,Pi.sub_apply,Pi.single_eq_same,Pi.single_eq_of_ne hne,
    Pi.single_eq_of_ne (Ne.symm hne),sub_zero,zero_sub] at eq
  have h2 : (2:K) = 0 := by linear_combination eq
  have ht := (algebraMap ℚ K).injective.ne (show (2:ℚ) ≠ 0 by decide)
  rw [map_ofNat,map_zero] at ht
  exact ht h2

theorem plane (hm : 3 ≤ m) (hs : m ≤ 4) (ha : Apart x)
    (hv : Vanish x y (m-1)) (hn : y ∉ affineLine x) :
    Function.Injective (fun i => (x i,y i)) ∧
      ∀ v : Vec K m, (∀ i j, i+j ≤ m-2 → contrast K m (x^i*y^j*v) = 0) ↔
        v ∈ affinePlane x y :=
  ⟨plane_distinct hm hs ha hv hn,fun v => (plane_criterion hm hs ha hv hn v).symm⟩

end StanleyM3.Pairing

