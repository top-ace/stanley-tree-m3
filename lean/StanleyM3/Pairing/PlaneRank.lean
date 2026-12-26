module
public import StanleyM3.Pairing.ClosedPlane

/-! Quadratic rank for four points on each side. A deficient rank makes
the kernel of pairing with x² on quadratic columns exactly the affine
plane. Removing the x-component of y determined by that pairing would
make multiplication preserve the plane. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Module Submodule
variable {K : Type} [Field K] {m i j n d b : ℕ}

variable {x y z : Vec K m}

theorem sq_test (x y : Vec K m) : x^2 ∈ tests x y 2 := by
  simpa using test_monomial x y (show 2+0 ≤ 2 by omega)

theorem rank_four_kernel (hp : 0 < m) (ha : Apart x) (hn : y ∉ affineLine x)
    (hv : Vanish x y 3) (ht : form K m (x^2) (x^2) ≠ 0)
    (hd : finrank K (tests x y 2) ≤ 4) (hz : z ∈ tests x y 2)
    (he : form K m z (x^2) = 0) : z ∈ affinePlane x y := by
  let S := ({y,x,1} : Set (Vec K m))
  let V := span K (insert (x^2) S)
  have hle : affinePlane x y ≤ V := span_mono (Set.subset_insert ..)
  have hs : x^2 ∈ V := subset_span (Set.mem_insert ..)
  have hh (u) (hu : u ∈ affinePlane x y) : form K m u (x^2) = 0 :=
    hv.pair (plane_tests _ _ hu) (sq_test _ _) le_rfl
  have hlt : affinePlane x y < V :=
    lt_of_le_not_ge hle (fun h => ht (hh _ (h hs)))
  have hu : V ≤ tests x y 2 := by
    apply Submodule.span_le.mpr
    rw [Set.insert_subset_iff]
    exact ⟨sq_test x y,Submodule.span_le.mp ((plane_tests x y).trans
      (tests_mono (by decide : 1 ≤ 2) _ _))⟩
  have heq := Submodule.eq_of_le_of_finrank_le hu
    (hd.trans (show 4 ≤ finrank K V from Nat.lt_of_le_of_lt (plane_size hp ha hn)
      (Submodule.finrank_lt_finrank_of_lt hlt)))
  rw [← heq] at hz
  obtain ⟨c,u,h₀,rfl⟩ := mem_span_insert.mp hz
  rw [map_add,LinearMap.add_apply,hh _ h₀,add_zero,map_smul,LinearMap.smul_apply,
    smul_eq_mul] at he
  rw [(mul_eq_zero.mp he).resolve_right ht,zero_smul,zero_add]
  exact h₀

variable [Algebra ℚ K]

theorem quadratic_rank (hm : m = 4) (ha : Apart x) (hv : Vanish x y 3)
    (hn : y ∉ affineLine x) : 5 ≤ finrank K (tests x y 2) := by
  by_contra! hd
  have ht : form K m (x^2) (x^2) ≠ 0 := by
    rw [form_apply,← pow_add,show (2:ℕ)+2=m by omega]
    exact top_contrast (by omega) ha (y := y) (hv.small (by omega))
  let c := form K m (x*y) (x^2) / form K m (x^2) (x^2)
  let z := y - c • x
  have hz : z ∈ affinePlane x y :=
    sub_mem (second_plane _ _) (Submodule.smul_mem _ _ (first_plane _ _))
  have hxz : x*z ∈ affinePlane x y := by
    apply rank_four_kernel (by omega) ha hn hv ht (by omega)
      (test_product (plane_tests _ _ (first_plane _ _)) (plane_tests _ _ hz))
    rw [show z = _ from rfl,mul_sub,mul_smul_comm,← sq,map_sub,LinearMap.sub_apply,
      map_smul,LinearMap.smul_apply,smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ ht).symm
  have hzz : z^2 ∈ affinePlane x y := by
    apply rank_four_kernel (by omega) ha hn hv ht (by omega)
      (test_pow (plane_tests _ _ hz) 2)
    have hh := hv.plane (by decide : 2 ≤ 3) hxz hxz
    rw [form_apply,← sq,mul_pow,mul_comm] at hh
    exact hh
  have heq := plane_shift x y c
  have hc : z ∈ affineLine x := by
    apply closed_affine ha
    · intro f hf
      rw [show affinePlane x z = affinePlane x y from heq] at hf
      exact hv.zero (tests_mono (by decide : 1 ≤ 3) _ _ (plane_tests _ _ hf))
    · rw [show affinePlane x z = affinePlane x y from heq]; exact hxz
    rw [show affinePlane x z = affinePlane x y from heq]; exact hzz
  apply hn
  have hh := add_mem hc (Submodule.smul_mem (affineLine x) c (index_line x))
  rwa [show z = _ from rfl,sub_add_cancel] at hh

end StanleyM3.Pairing

