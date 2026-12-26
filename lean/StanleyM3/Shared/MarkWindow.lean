module
public import StanleyM3.Shared.Grid

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open Pairing (Direction Op Low)
open MvPolynomial (pderiv)

def raise (a : ℕ) : R →+* R[X] :=
  (taylorAlgHom (p a)).toRingHom.comp (mark a).toRingHom

theorem raise_Q (hx : x.order = a) : raise a x.Q = C x.Q + X := by
  change taylor (p a) (mark a x.Q) = _
  rw [marked_Q hx,map_add,taylor_X,taylor_C,tailQ,hx,map_sub]
  ring

theorem raise_fixed (hh : pderiv a F = 0) : raise a F = C F := by
  have hm : mark a F = C F := by
    apply Polynomial.funext
    intro b
    rw [mark_eval,eval_C]
    apply HFT.unchanged
    intro i hi
    simp [show i ≠ a from fun he => avoids hh (he ▸ hi)]
  change taylor (p a) (mark a F) = _
  rw [hm,taylor_C]

theorem raise_deriv (a j : ℕ) (F : R) :
    pd a j F = j.factorial • (raise a F).coeff j := by
  change _ = j.factorial • (taylor (p a) (mark a F)).coeff j
  have hv : subst a (p a) (pd a j F) = pd a j F := by
    apply HFT.unchanged
    intro i _
    split <;> simp_all
  conv_lhs => rw [← hv,← mark_eval,mark_pd,← factorial_smul_hasseDeriv]
  rw [taylor_coeff,LinearMap.smul_apply,eval_smul]

theorem raise_low (hl : Agree (n+a*j) F 0) :
    Agree n ((raise a F).coeff j) 0 := by
  apply Pairing.remove_factorial
  rw [← raise_deriv]
  suffices ∀ j, Agree (n+a*j) F 0 → Agree n (pd a j F) 0 from this _ hl
  intro t ht
  clear hl
  induction t generalizing n with
  | zero => rw [Nat.mul_zero,add_zero] at ht;exact ht
  | succ t ih =>
    rw [pd_succ]
    have he := (ih (n:=n+a) (by rw [add_assoc,add_comm a,← Nat.mul_succ];exact ht)).pd a
    rwa [map_zero,Nat.add_sub_cancel] at he

theorem board_raise (ha : ∀ x ∈ l, x.order = a) {f : RTree → R}
    (hf : ∀ x ∈ l, pderiv a (f x) = 0) :
    (Pairing.pencil f l).map (raise a) = board Q f l := by
  change (lin Q f l).map _ = _
  rw [lin_map,board,lin,lin]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro z hz
  simp only [Function.comp_def,raise_Q (ha z hz),raise_fixed (hf z hz)]

def Loss (d : ℕ) (D : Op) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃F : R⦄, Agree (d+n) F 0 → Agree n (D F) 0

variable {D E' : Op} {L : ℕ} {c : ℕ → ℕ}

theorem Loss.iterate (hd : Loss d D) (hf : Agree (j*d+n) F 0) :
    Agree n ((D^j) F) 0 := by
  induction j generalizing n with
  | zero => simpa using hf
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp]
    apply hd
    rw [Nat.succ_mul,add_assoc] at hf
    exact ih hf

theorem board_low (g : Pairing.Gamma a m s k l h u) {f : RTree → R}
    (hd : Direction a L c D) (ht : L < a) (hh : Loss d D)
    (hf : ∀ x ∈ l+h, D x.Q = f x) (hi : j*d+(n+a*r) ≤ (m-1)*a+s+1) :
    Agree n (((board Q f l - board Q f h).coeff j).coeff r) 0 := by
  have he := hh.iterate ((agree_sub.mpr g.original).mono hi)
  rw [← Pairing.bigDelta,Pairing.pencil_difference g.toPair hd hf] at he
  have he' := raise_low (Pairing.remove_factorial he)
  have hh' (x) (hx : x ∈ l+h) : pderiv a (f x) = 0 := by
    rw [← hf x hx]
    exact hd.affine ((bounds x).1.trans_eq (g.maximal x hx)) _ ht
  rw [Pairing.panel,← coeff_map,Polynomial.map_sub,
    board_raise g.left (fun z hz => hh' z (by simp [hz])),
    board_raise g.right (fun z hz => hh' z (by simp [hz]))] at he'
  exact he'

end StanleyM3.Shared
