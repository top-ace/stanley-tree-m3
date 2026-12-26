module
public import StanleyM3.Cross.Factors

/-! Every row has the same number of opposite occurrences of its own upper type. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

variable {a m s c k w i j n e r : ℕ} {l h u v t : Multiset RTree} {x y z : RTree}
variable {A B F G : R}

theorem power_le (hp : Prime A) (hn : ¬A ∣ F) (he : A^i * F = A^j * G) : j ≤ i := by
  by_contra! hij
  have hd : A^(i+1) ∣ A^i * F := he.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow _ hij) G
  rw [pow_succ] at hd
  exact hn ((mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp hd)

theorem power_eq (hp : Prime A) (hf : ¬A ∣ F) (hg : ¬A ∣ G) (he : A^i * F = A^j * G) :
    i = j := le_antisymm (power_le hp hg he.symm) (power_le hp hf he)

variable (q : Mixed a m s c k l h u v)
include q

theorem Mixed.z_power (hx : x ∈ l) (ht : t ⊆ h) :
    ∃ F : R, ¬p (a-k) ∣ F ∧ (cross (line a k) t x).trailingCoeff *
      p (a-k)^((t.map (kind k)).count (kind k x)) = p (a-k)^t.card * F := by
  induction t using Multiset.induction_on with
  | empty =>
    refine ⟨1,(zp _).not_dvd_one,?_⟩
    simp [cross,trailingCoeff_eq_coeff_zero (show (1:R[X]).coeff 0 ≠ 0 by simp)]
  | @cons y t ih =>
    obtain ⟨F,hF,hE⟩ := ih (fun _ hu => ht (Multiset.mem_cons_of_mem hu))
    have hy := ht (Multiset.mem_cons_self ..)
    rw [HighCol.cross_cons,trailingCoeff_mul,Multiset.map_cons,Multiset.count_cons,
      Multiset.card_cons,pow_add,pow_succ]
    by_cases he : kind k y = kind k x
    · refine ⟨(line a k y-line a k x).trailingCoeff*F,
        fun hd => ((zp _).dvd_mul.mp hd).elim (q.regular hx hy he) hF,?_⟩
      rw [he,ite_eq_left rfl,pow_one]
      linear_combination p (a-k)*(line a k y-line a k x).trailingCoeff * hE
    refine ⟨principal k x y*F,fun hd => ((zp _).dvd_mul.mp hd).elim
      (not_dvd_z (q.principal_pd hx hy) (q.principal_ne hx hy)) hF,?_⟩
    rw [ite_eq_right (Ne.symm he),pow_zero,mul_one,q.trail hx hy,multiplier,ite_eq_right he]
    linear_combination p (a-k)*principal k x y * hE

theorem Mixed.same_count (qr : Rows (line a k) l h w) (hx : x ∈ l) (hz : z ∈ l) :
    (h.map (kind k)).count (kind k x) = (h.map (kind k)).count (kind k z) := by
  obtain ⟨F,hF,hE⟩ := q.z_power hx (Multiset.Subset.refl h)
  obtain ⟨G,hG,hD⟩ := q.z_power hz (Multiset.Subset.refl h)
  rw [qr.common x hx z hz] at hE
  apply power_eq (zp (a-k)) hG hF
  apply mul_left_cancel₀ (pow_ne_zero h.card (zp (a-k)).ne_zero)
  rw [mul_left_comm _ _ G,mul_left_comm _ _ F,← hE,← hD]
  ring

theorem Mixed.cover (qr : Rows (line a k) l h w) : l.map (kind k) ⊆ h.map (kind k) := by
  obtain ⟨x,hx,y,hy,he⟩ := q.kind_shared
  intro c hc
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hc
  apply Multiset.count_pos.mp
  rw [q.same_count qr hz hx,he]
  exact Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ hy)

theorem Mixed.right_vary (qr : Rows (line a k) l h w) : ¬Common h (kind k) := by
  intro hh
  have he (x) (hx : x ∈ l+h) : ∃ y ∈ h, kind k y = kind k x := by
    rcases Multiset.mem_add.mp hx with hx|hx
    · exact Multiset.mem_map.mp (q.cover qr (Multiset.mem_map_of_mem _ hx))
    exact ⟨x,hx,rfl⟩
  apply q.kind_varying
  intro x hx y hy
  obtain ⟨x',hx',he'⟩ := he x hx
  obtain ⟨y',hy',hf'⟩ := he y hy
  exact he'.symm.trans ((hh x' hx' y' hy').trans hf')

end StanleyM3.Cross
