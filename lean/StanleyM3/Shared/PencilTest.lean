module
public import StanleyM3.Shared.Unmarked

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open Pairing (Gamma)
open scoped Classical
variable {K : Type} [Field K] (φ : Z →+* K) {f : RTree → Z} {G₀ : Z}

def omitted (φ : Z →+* K) (f : RTree → Z) (l : Multiset RTree) (b : K) :=
  l.filter fun x => φ (f x) ≠ b

theorem omitted_card (he : l.map f = h.map f) (b : K) :
    (omitted φ f l b).card = (omitted φ f h b).card := by
  have eq (t : Multiset RTree) : (omitted φ f t b).card =
      ((t.map f).filter fun z => φ z ≠ b).card := by
    rw [Multiset.filter_map,Multiset.card_map]
    exact congrArg Multiset.card (@Multiset.filter_congr _ _ _ _ _ t fun _ _ => Iff.rfl)
  rw [eq,eq,he]

theorem filter_eq {p q : RTree → Prop} {d : DecidablePred p} {d' : DecidablePred q}
    {l : Multiset RTree} (hh : ∀ x ∈ l, p x ↔ q x) :
    @Multiset.filter _ p d l = @Multiset.filter _ q d' l :=
  @Multiset.filter_congr _ p q d d' l hh

theorem pencil_bound (l : Multiset RTree) (b : Z) :
    (pencil φ (fun z => f z - b) l).natDegree ≤ (omitted φ f l (φ b)).card := by
  unfold pencil
  apply (lin_bound ..).trans
  unfold omitted
  apply le_of_eq
  congr 1
  apply filter_eq
  intro z _
  simp [sub_eq_zero]

theorem powers_off (g : Gamma a m s k l h u) (hx : x ∈ l) (s : Multiset RTree)
    (hs : s ≤ h) : X^(k*s.card) ∣ (s.map fun z => atom φ z - atom φ x).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz : z ∈ h := Multiset.mem_of_le hs (Multiset.mem_cons_self ..)
    have ha := atom_low φ (g.right z hz) (g.left x hx) (by have := g.short;omega)
      (g.failure.prefix.cross hx hz).symm
    rw [Multiset.card_cons,Nat.mul_succ,add_comm,pow_add,Multiset.map_cons,Multiset.prod_cons]
    exact mul_dvd_mul ha (ih ((Multiset.le_cons_self ..).trans hs))

def test (φ : Z →+* K) (f : RTree → Z) (x : RTree) :=
  -atom φ x*C ((φ (f x))⁻¹)

theorem test_self (hne : φ (f x) ≠ 0) {z : RTree} (hz : φ (f z) = φ (f x)) :
    atom φ z + test φ f x*C (φ (f z)) = atom φ z-atom φ x := by
  rw [test,hz,mul_assoc,← map_mul,inv_mul_cancel₀ hne,map_one,mul_one,sub_eq_add_neg]

theorem test_value (hne : φ (f x) ≠ 0) (hc : ∀ z ∈ h, φ (f z) ≠ φ (f x)) :
    ((pencil φ f h).eval (test φ f x)).coeff 0 ≠ 0 := by
  rw [pencil,lin_eval]
  induction h using Multiset.induction_on with
  | empty => simp
  | cons z h ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,coeff_edge (fun _ hl => (Nat.not_lt_zero _ hl).elim)]
    refine mul_ne_zero ?_ (ih fun y hy => hc y (by simp [hy]))
    rw [coeff_add,atom_unit,coeff_edge (fun _ hl => (Nat.not_lt_zero _ hl).elim),coeff_C_zero,
      test,coeff_edge (fun _ hl => (Nat.not_lt_zero _ hl).elim),coeff_neg,atom_unit,coeff_C_zero,
      neg_mul,neg_mul,one_mul,← sub_eq_add_neg,sub_ne_zero]
    intro he
    apply hc z (by simp)
    calc
      _ = φ (f x) * (φ (f x))⁻¹ * φ (f z) := by rw [mul_inv_cancel₀ hne,one_mul]
      _ = _ := by rw [mul_assoc,← he,mul_one]


theorem trade_degree (g : Gamma a m s k l h u) (hx : x ∈ l)
    (hne : φ (f x) ≠ 0) (hv : φ (differenceZ l h) ≠ 0)
    (hd : X^n ∣ (pencil φ f h).eval (test φ f x)) :
    n+k*(omitted φ f h (φ (f x))).card < a := by
  let s := omitted φ f h (φ (f x))
  let t := h.filter fun z => ¬(φ (f z) ≠ φ (f x))
  have e : s+t=h := Multiset.filter_add_not _ _
  have hl : ∀ z ∈ s, φ (f z) ≠ φ (f x) := fun z hz => (Multiset.mem_filter.mp hz).2
  have hz : (pencil φ f t).eval (test φ f x) = (t.map fun z => atom φ z-atom φ x).prod := by
    rw [pencil,lin_eval]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun z h =>
      test_self φ hne (not_not.mp (Multiset.mem_filter.mp h).2))
  have hm : pencil φ f h = pencil φ f t * pencil φ f s := by
    calc
      _ = pencil φ f (t+s) := congrArg (pencil φ f) (by rw [add_comm,e])
      _ = _ := by simp [pencil,lin]
  rw [hm,eval_mul,hz] at hd
  have hd' := cancel_mod (test_value φ hne hl) hd
  have hs : s ≤ h := Multiset.le_iff_exists_add.mpr ⟨t,e.symm⟩
  have hp := powers_off φ g hx s hs
  by_contra! he
  apply unmarked_nonzero φ g hx hv
  refine (pow_dvd_pow _ he).trans ?_
  conv_rhs => rw [← e]
  rw [pow_add,Multiset.map_add,Multiset.prod_add,mul_comm _ (t.map _).prod]
  exact mul_dvd_mul hd' hp

theorem residual_test (g : Gamma a m s k l h u) (hg : G₀ ≠ 0)
    (hc : ∀ z ∈ l+h, θ k z - θ k y = G₀ * f z)
    (hl : (pencil φ f l).natDegree ≤ d) (hh : (pencil φ f h).natDegree ≤ d)
    (hd : d ≤ m-2) (hx : x ∈ l) (hne : φ (f x) ≠ 0) :
    X^(a-k*d) ∣ (pencil φ f h).eval (test φ f x) := by
  have h₀ : (pencil φ f l).eval (test φ f x) = 0 := by
    rw [pencil,lin_eval]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨x,hx,
      (test_self φ hne rfl).trans (sub_self _)⟩)
  have e : X^(a-k*d) ∣ (pencil φ f l - pencil φ f h).eval (test φ f x) := by
    apply dvd_eval
    intro j
    by_cases hj : j ≤ d
    · exact (pow_dvd_pow _ (Nat.sub_le_sub_left (Nat.mul_le_mul_left k hj) a)).trans
        (residual_prefix φ g hg hc (hj.trans hd))
    rw [coeff_eq_zero_of_natDegree_lt ((natDegree_sub_le ..).trans_lt
      ((max_le hl hh).trans_lt (by omega)))]
    exact dvd_zero _
  rw [eval_sub,h₀,zero_sub] at e
  exact dvd_neg.mp e

end StanleyM3.Shared
