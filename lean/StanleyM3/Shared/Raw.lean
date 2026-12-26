module
public import StanleyM3.Shared.LineInjective

@[expose] public section
noncomputable section
namespace StanleyM3.Shared
open RTree Polynomial M3 HFT.IntegralTree
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

variable {S : Type} [CommRing S] {A' B' : RTree → S[X]}

theorem mul_budget {P Q : S[X]} (h : P.natDegree ≤ a)
    (hh : ∀ d, d+a ≥ i → Q.coeff d = 0) : (P*Q).coeff i = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨d,e⟩ he
  have hv := Finset.mem_antidiagonal.mp he
  change d+e=i at hv
  by_cases h' : a < d
  · rw [coeff_eq_zero_of_natDegree_lt (h.trans_lt h'),zero_mul]
  rw [hh e (by omega),mul_zero]

theorem raw_high (ha : ∀ x ∈ l, (A' x).natDegree ≤ a)
    (hb : ∀ x ∈ l, (B' x).natDegree ≤ k)
    (hi : l.card*a < j*(a-k)+(i+a*r)) (hk : k ≤ a) :
    (((board A' B' l).coeff j).coeff r).coeff i = 0 := by
  induction l using Multiset.induction_on generalizing i j r with
  | empty => cases j <;> cases r <;> cases i <;> simp_all [board,lin,coeff_one]
  | cons x l ih =>
    rw [Multiset.card_cons,Nat.succ_mul] at hi
    have h₁ {i j r : ℕ} := ih (i:=i) (j:=j) (r:=r)
      (fun y hy => ha y (by simp [hy])) (fun y hy => hb y (by simp [hy]))
    rw [board_cons,coeff_add,coeff_add,mul_budget (ha x (by simp))
      (fun d hd => h₁ (i:=d) (j:=j) (r:=r) (by omega)),zero_add]
    have h₂ : (if 1 ≤ r then ((board A' B' l).coeff j).coeff (r-1) else 0).coeff i = 0 := by
      split
      · next h =>
          apply h₁
          rw [show a*r=a*(r-1)+a by rw [← Nat.mul_succ]; congr 1;omega] at hi
          omega
      exact coeff_zero _
    rw [h₂,zero_add]
    split
    · next h =>
        have h' : j*(a-k)=(j-1)*(a-k)+(a-k) := by rw [← Nat.succ_mul];congr 1;omega
        rw [h'] at hi
        exact mul_budget (hb x (by simp)) (fun d hd => h₁ (i:=d) (j:=j-1) (r:=r) (by omega))
    exact coeff_zero _

def raw (ψ : R →+* S) (a k : ℕ) (l h : Multiset RTree) :=
  plane (readout ψ ∘ Q) (readout ψ ∘ slope (a-k)) l -
  plane (readout ψ ∘ Q) (readout ψ ∘ slope (a-k)) h

theorem raw_entry (ψ : R →+* S) (a k i j r : ℕ) (l h : Multiset RTree) :
    (((raw ψ a k l h).coeff i).coeff j).coeff r =
      (readout ψ (cell Q (slope (a-k)) l h j r)).coeff i := by
  rw [raw,plane_eq,plane_eq,← map_sub cycle,cycle_entry]
  have h₀ := cell_map Q (slope (a-k)) l h j r
  rw [readout,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,h₀]
  change (cell (readout ψ ∘ Q) (readout ψ ∘ slope (a-k)) l h j r).coeff i = _
  have hh (f : RTree → R) : (mapRingHom ψ) ∘ wt ∘ f = readout ψ ∘ f := rfl
  have h₁ (P : R[X][X][X]) :
      mapRingHom ψ ((P.coeff j).coeff r) =
        ((P.map (mapRingHom (mapRingHom ψ))).coeff j).coeff r := by
    rw [coeff_map]
    exact (coeff_map _ _).symm
  have h₂ (t : Multiset RTree) :
      mapRingHom ψ (((board (wt ∘ Q) (wt ∘ slope (a-k)) t).coeff j).coeff r) =
      ((board (readout ψ ∘ Q) (readout ψ ∘ slope (a-k)) t).coeff j).coeff r := by
    rw [h₁,board_map,hh,hh]
  simp only [cell,coeff_sub,map_sub,h₂]


theorem raw_bounds (ψ : R →+* S) (g : Pairing.Gamma a m s k l h u)
    (hne : (((raw ψ a k l h).coeff i).coeff j).coeff r ≠ 0) :
    (m-1)*a+s < j*(a-k)+(i+a*r) ∧ j*(a-k)+(i+a*r) ≤ m*a := by
  have hh := g.short
  constructor
  · by_contra! hi
    have w := g.stage le_rfl g.short g.upper
    have hv : Loss (a-k) (Pairing.part (a-k)) := by
      simpa only [one_smul] using loss_atom (i:=0) (j:=a-k) (d:=a-k) (A:=1)
        (fun _ h => by omega) (by omega)
    have he := board_low g (w.free (j:=k) le_rfl (.inr rfl)) (by omega) hv
      (f:=slope (a-k)) (fun _ _ => rfl) (j:=j) (n:=i+1) (r:=r) (by omega)
    apply hne
    rw [raw_entry,read_entry,cell,layers_agree he (Nat.lt_succ_self _),map_zero]
  by_contra! hi
  have e (t : Multiset RTree) (ht : t.card=m) (ho : ∀ x ∈ t, x.order=a) :
      (((plane (readout ψ ∘ Q) (readout ψ ∘ slope (a-k)) t).coeff i).coeff j).coeff r = 0 := by
    rw [plane_eq,cycle_entry]
    apply raw_high (a:=a) (k:=k) _ _ (by rwa [ht]) (by omega)
    · intro x hx
      exact Polynomial.natDegree_map_le.trans ((bounds x).1.trans_eq (ho x hx))
    intro x hx
    exact Polynomial.natDegree_map_le.trans ((slope_bound (ho x hx) _).trans (by omega))
  apply hne
  rw [raw,coeff_sub,coeff_sub,coeff_sub,e _ g.lenL g.left,e _ g.lenR g.right,sub_self]

theorem raw_thin (ψ : R →+* S) (g : Pairing.Gamma a m s k l h u) (i : ℕ) :
    Thin ((raw ψ a k l h).coeff i) := by
  intro j r d hr hd
  have hl := (raw_bounds ψ g hr).1
  have hu := (raw_bounds ψ g hd).2
  by_contra! hh
  have hn := Nat.mul_le_mul_left a (show r+1 ≤ d by omega)
  rw [Nat.mul_succ] at hn
  have hm : (m-1)*a+a=m*a := by rw [← Nat.succ_mul,show (m-1).succ=m by have := g.three;omega]
  omega

end StanleyM3.Shared
