module
public import StanleyM3.Pairing.Invisible

/-! Evaluate the first layer in the original three marks. In the
degree-(m-1) part the maximum mark can be replaced by an earlier
present mark because its constant is also one. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {e : ℕ} {f g : RTree → R} {ε : ℚ}

def raw (a k L e i : ℕ) (ε z w : ℚ) (x : RTree) : R :=
  scalar w * effSlope a L e x +
    (scalar z*slope (a-k) x + scalar (-1-ε*z)*slope (a-i) x)

def tested (k : ℕ) (f : RTree → R) (z w : ℚ) (x : RTree) :=
  scalar w * f x + baseSlope k z x

def peak (k : ℕ) (g : RTree → R) (z w : ℚ) (x : RTree) :=
  (1+scalar z)*label k x + scalar w*g x

def Prior (l h : Multiset RTree) (k i : ℕ) : Prop :=
  i < k ∧ ∀ x ∈ l+h, Present x i

theorem Gamma.zero_prior (g : Gamma a m s k l h u) : Prior l h k 0 :=
  ⟨g.positive,fun _ _ => present_zero _⟩

theorem Unmatched.prior (w : Unmatched a m s k l h u) :
    Prior l h k (earlierIndex k s) :=
  ⟨by unfold earlierIndex; have := w.positive;omega,fun _ hx => w.earlier_present hx⟩

namespace Probe
variable (p : Probe a m s k L e l h u ε f g)
include p

theorem support_at (z w : ℚ) : Supports a L e (l+h) (tested k f z w) :=
  (p.support.scale (low_const _ _)).plus
    (((p.toStage.theta (.inl p.later)).scale (low_const _ _)).minus p.prefix_column)

theorem common_error (hp : Prior l h k i) (z : ℚ) :
    ∃ A, Low L A ∧ layer A 0 = 0 ∧ ∀ y ∈ l+h,
      scalar z*slope (a-k) y + scalar (-1-ε*z)*slope (a-i) y = baseSlope k z y + A := by
  obtain ⟨x,hx⟩ := p.exists_left
  have hx' : x ∈ l+h := Multiset.mem_add.mpr (.inl hx)
  have hs := p.left _ hx
  have hb := p.short
  have hi := hp.1
  have hl := p.later
  let A := scalar z*(slope (a-k) x-label k x) +
    scalar (-1-ε*z)*slope (a-i) x + initial x.P k
  refine ⟨A,?_,?_,?_⟩
  · exact (((low_const _ z).mul
      ((low_degree ((slope_bound hs _).trans (by omega))).sub (low_layer _ (by omega)))).add
      ((low_const _ _).mul (low_degree ((slope_bound hs _).trans (by omega))))).add
        (initial_low _ (by omega))
  · unfold A
    rw [Connected.layer_add,Connected.layer_add,layer_zero_mul (pure_scalar z),
      layer_zero_mul (pure_scalar _),StanleyM3.Path.layer_sub,slope_at_zero hs hb,
      slope_at_zero hs (show 2*i < a by omega),p.flag _ hx',bit,ite_eq_left (hp.2 x hx'),label,
      upper_low x p.positive,initial_const x p.positive]
    simp only [scalar,map_sub,map_neg,map_mul,map_one]
    ring
  intro y hy
  have h₀ : slope (a-i) y = slope (a-i) x :=
    p.failure.before.marks _ (by omega) _ hy _ hx'
  have h₁ : slope (a-k) y = slope (a-k) x-label k x+label k y := by
    linear_combination slope_difference p.toPair p.failure p.common hx' hy
  rw [h₀,h₁,baseSlope,initial_common p.toGamma hy hx']
  unfold A
  ring

theorem raw_eq (hp : Prior l h k i) (n : ℕ) (z w : ℚ) :
    T (m*k) n l h (raw a k L e i ε z w) = T (m*k) n l h (tested k f z w) := by
  obtain ⟨A,ha,h0,he⟩ := p.common_error hp z
  apply Invisible.compare p.toStage
    ((p.change.scale (low_const _ w)).plus (Invisible.common p.toStage ha h0))
    (p.support_at _ _)
  intro y hy
  rw [raw,tested,he y hy]
  ring

theorem tested_lead (hx : x ∈ l+h) (z w : ℚ) :
    WeightAt (shifted (tested k f z w) x) k (peak k g z w x) := by
  have hp := (weight_pure (pure_scalar w)).mul (p.lead x hx)
  rw [Nat.zero_add] at hp
  have he := (base_lead (x := x) (k := k) (by rw [p.maximal x hx]; have := p.short; omega) z).add hp
  unfold shifted at he ⊢
  rw [tested,add_comm (scalar w*_ ),← add_assoc]
  exact he

theorem equation (hp : Prior l h k i) (z w : ℚ) :
    T (m*k) m l h (raw a k L e 0 ε z w) +
      T (m*k) (m-1) l h (raw a k L e i ε z w) =
    product (peak k g z w) l - product (peak k g z w) h := by
  have he (t : Multiset RTree) (ht : t.card = m) (hs : ∀ y ∈ t, y ∈ l+h) :
      layer (product (shifted (tested k f z w)) t) (m*k) = product (peak k g z w) t := by
    rw [← ht]
    exact (weight_product (f := shifted (tested k f z w)) (f' := peak k g z w)
      (fun y hy => p.tested_lead (hs y hy) z w)).value
  rw [p.raw_eq p.zero_prior,p.raw_eq hp,add_comm,← p.at_one (p.support_at z w),
    StanleyM3.Path.layer_sub,he l p.lenL (fun _ hy => Multiset.mem_add.mpr (.inl hy)),
      he h p.lenR (fun _ hy => Multiset.mem_add.mpr (.inr hy))]

end Probe
end StanleyM3.Pairing

