module
public import StanleyM3.Pairing.Signed

/-! Evaluation of polynomials of bounded total degree in two columns. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Module Submodule
variable {K : Type} [Field K] {m i j n d b : ℕ}

variable {x y u v : Vec K m}

def tests (x y : Vec K m) (d : ℕ) : Submodule K (Vec K m) :=
  span K {z | ∃ i j : ℕ, i+j ≤ d ∧ x^i*y^j = z}

def Vanish (x y : Vec K m) (d : ℕ) : Prop :=
  ∀ i j, i+j ≤ d → contrast K m (x^i*y^j) = 0

theorem test_monomial (x y : Vec K m) (h : i+j ≤ d) : x^i*y^j ∈ tests x y d :=
  subset_span ⟨i,j,h,rfl⟩

theorem tests_mono (h : b ≤ d) (x y : Vec K m) : tests x y b ≤ tests x y d := by
  apply span_mono
  rintro _ ⟨i,j,hij,rfl⟩
  exact ⟨i,j,hij.trans h,rfl⟩

theorem test_product (hu : u ∈ tests x y i) (hv : v ∈ tests x y j) :
    u*v ∈ tests x y (i+j) := by
  induction hu using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add u w _ _ hu hw => rw [add_mul]; exact add_mem hu hw
  | smul a z _ hz => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hz
  | mem z hz =>
    obtain ⟨r,s,hrs,rfl⟩ := hz
    induction hv using Submodule.span_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add u w _ _ hu hw => rw [mul_add]; exact add_mem hu hw
    | smul a z _ hz => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hz
    | mem z hz =>
      obtain ⟨c,d,hcd,rfl⟩ := hz
      rw [mul_mul_mul_comm,← pow_add,← pow_add]
      exact test_monomial x y (by omega)

theorem test_pow (hu : u ∈ tests x y 1) (n : ℕ) : u^n ∈ tests x y n := by
  induction n with
  | zero => simpa using test_monomial x y (show 0+0 ≤ 0 by omega)
  | succ n ih => rw [pow_succ]; exact test_product ih hu

theorem plane_tests (x y : Vec K m) : affinePlane x y ≤ tests x y 1 := by
  rw [affinePlane,Submodule.span_le]
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl|rfl
  · simpa using test_monomial x z (show 0+1 ≤ 1 by omega)
  · simpa using test_monomial z y (show 1+0 ≤ 1 by omega)
  simpa using test_monomial x y (show 0+0 ≤ 1 by omega)

theorem Vanish.zero (h : Vanish x y d) (hu : u ∈ tests x y d) : contrast K m u = 0 := by
  induction hu using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r,s,hrs,rfl⟩ := hz
    exact h _ _ hrs
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add,ha,hb,zero_add]
  | smul c _ _ hz => rw [map_smul,hz,smul_zero]

theorem Vanish.pair (h : Vanish x y d) (hu : u ∈ tests x y i) (hv : v ∈ tests x y j)
    (hij : i+j ≤ d) : form K m u v = 0 :=
  h.zero (tests_mono hij _ _ (test_product hu hv))

theorem Vanish.plane (h : Vanish x y d) (hd : 2 ≤ d)
    (hu : u ∈ affinePlane x y) (hv : v ∈ affinePlane x y) :
    form K m u v = 0 := h.pair (plane_tests _ _ hu) (plane_tests _ _ hv) hd

theorem Vanish.small (h : Vanish x y d) (hi : i ≤ d) : Vanish x y i :=
  fun _ _ hh => h _ _ (hh.trans hi)

theorem ortho_tests : u ∈ (form K m).orthogonal (tests x y d) ↔
    ∀ i j, i+j ≤ d → contrast K m (x^i*y^j*u) = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun h i j hij => h _ (test_monomial _ _ hij),?_⟩
  intro h v hv
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r,s,hrs,rfl⟩ := hz
    exact h _ _ hrs
  | zero => simp
  | add a b _ _ ha hb => rw [map_add,LinearMap.add_apply,ha,hb,zero_add]
  | smul c _ _ hz => rw [map_smul,LinearMap.smul_apply,hz,smul_zero]

theorem self_orthogonal_three (hm : m = 3) (ha : Apart x)
    (hv : Vanish x y 2) (hn : y ∉ affineLine x) :
    affinePlane x y = (form K m).orthogonal (affinePlane x y) := by
  apply Submodule.eq_of_le_of_finrank_le
  · intro z hz
    exact LinearMap.BilinForm.mem_orthogonal_iff.mpr (fun _ hu => hv.plane le_rfl hu hz)
  rw [LinearMap.BilinForm.finrank_orthogonal (form_nondegenerate _ _),vec_size]
  have := plane_size (by omega) ha hn
  omega

end StanleyM3.Pairing

