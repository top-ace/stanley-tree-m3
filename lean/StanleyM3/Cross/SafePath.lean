module
public import StanleyM3.Cross.Safe

/-! Transport of a silent profile through a marked path. -/
@[expose] public section
noncomputable section
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open StanleyM3.Disjoint (Series geom Close geom_zero geom_close geom_coeff geom_layer geom_pure
  geom_U geom_sub geom_plug mono_dvd)
open HFT.High (barR)
variable {a s c k w H J d e δ j n i r t b D g σ q S : ℕ} {l h u v : Multiset RTree}
variable {x y W U : Fin 3 → RTree} {P : Fin 3 → List RTree} {T : List RTree}
variable {z z' : RTree} {u₀ v₀ i₀ t₀ b₀ : Fin 3}
variable {A B C' : Series} {Y Z L M F G : TripleSeries}
variable {α β κ K h₀ d₀ : ℕ} {W₀ : Fin 3 → RTree} {P₀ : Fin 3 → List RTree}
variable {V : ℕ} {B₀ : TripleSeries}

inductive SafePath (B : TripleSeries) (V n : ℕ) : (Fin 3 → List RTree) → Prop where
  | nil : SafePath B V n (fun _ => [])
  | cons {W : Fin 3 → RTree} {P : Fin 3 → List RTree} {d : ℕ}
      (size : ∀ i,(W i).order=d) (frame : Safe B V n (cutP W))
      (next : SafePath B V n P) : SafePath B V n (fun i => W i :: P i)

theorem SafePath.append (h₁ : SafePath B₀ V n P) (h₂ : SafePath B₀ V n P₀) :
    SafePath B₀ V n (fun i => P i++P₀ i) := by
  induction h₁ with
  | nil => simpa only [List.nil_append]
  | cons hs hf _ ih => simp only [List.cons_append];exact .cons hs hf ih

theorem common_path (hc : ∑ i,B₀ i=0) (T : List RTree) :
    SafePath B₀ V n (fun _ => T) := by
  induction T with
  | nil => exact .nil
  | cons z T ih =>
    exact .cons (W:=fun _ => z) (fun _ => rfl) (safe_common hc (fun _ => rfl)) ih

theorem marked_completion {A : Fin 3 → R}
    (ha : Safe (pi0 F σ) V n (fun i => geom (A i))) (j : ℕ) :
    Safe (pi0 F σ) V n (fun i => geom (complete j (A i))) := by
  simp only [complete,map_sum,map_mul,geom_layer]
  apply safe_sum
  intro t _
  exact (ha.cell t).scale _

theorem frame_lower (hc : ∑ i,B₀ i=0) (hn : n≤2*V)
    (hs : ∀ i,(y i).order=a) (hx : ∀ i,x i=link (W i) (y i))
    (hw : Safe B₀ V n (cutP W)) (hp : Safe B₀ V n (cutP x)) :
    Safe B₀ V n (cutP y) := by
  have hq : Safe B₀ V n (cutP W*cutQ y) := by
    rw [show cutP W*cutQ y=cutP x from funext fun i => by
      rw [Pi.mul_apply,cutP,cutQ,cutP,hx,P_link,map_mul]]
    exact hp
  have hu : Safe B₀ V n (fun i => geom (y i).U) :=
    safe_common hc (fun i => geom_U ((hs i).trans (hs 0).symm))
  have he := (hq.cancel hw (cutP_zero _) hc hn).sub hu
  rw [show cutQ y-(fun i => geom (y i).U)=cutP y from funext fun i => by
    rw [Pi.sub_apply,cutQ,cutP,Q_eq,map_add,add_sub_cancel_right]] at he
  exact he

theorem frame_upper (hc : ∑ i,B₀ i=0) (hn : n≤2*V)
    (hs : ∀ i,(x i).order=a) (hx : ∀ i,x i=link (W i) (y i))
    (hw : Safe B₀ V n (cutP W)) (hp : Safe B₀ V n (cutP x))
    (hd : ∀ i,(W i).order=d) (hj : d≤j) (ha : 2*j<a)
    (he : Safe B₀ V n (cutE (a-d) (j-d) y)) (hb : B₀=pi0 F σ) :
    Safe B₀ V n (cutE a j x) := by
  subst B₀
  have hv : (fun i => geom (pderiv (a-j) (x i).P))=cutP W*cutE (a-d) (j-d) y := by
    funext i
    have hh := (W i).P_degree
    rw [hx,P_link,pderiv_mul,Connected.pderiv_of_degree
      (hh.trans (by rw [hd];omega : (W i).order<a-j)),zero_mul,zero_add,map_mul,
      Pi.mul_apply,cutP,cutE,show a-d-(j-d)=a-j by omega]
    rfl
  have h₀ : cutE a j x = cell (cutP x) j+(fun i => geom (pderiv (a-j) (x i).P))+
      (fun i => geom (complete j (pderiv (a-j) (x i).P))) := by
    funext i
    have ht := Connected.pderiv_Q (x i) (j:=j) (by rw [hs];omega)
    rw [hs] at ht
    rw [cutE,slope,ht,map_add,map_add,geom_layer,Pi.add_apply,Pi.add_apply,cell,cutP]
  have hm : Safe (pi0 F σ) V n (fun i => geom (pderiv (a-j) (x i).P)) := by
    rw [hv];exact hw.mul he hc hn
  rw [h₀]
  exact ((hp.cell j).add hm).add (marked_completion hm j)


theorem SafePath.mark (hf : SafePath (pi0 F σ) V n P)
    (hc : ∑ i,pi0 F σ i=0) (hn : n≤2*V)
    (ho : ∀ i,(x i).order=a) (hs : ∀ i,span (P i)=j) (ha : 2*j<a)
    (hx : ∀ i,x i=plug (P i) (y i)) (hp : Safe (pi0 F σ) V n (cutP x)) :
    Safe (pi0 F σ) V n (cutE a j x) := by
  induction hf generalizing x a j with
  | nil =>
    have he : j=0 := (hs 0).symm
    apply safe_common hc
    intro i
    rw [he,cutE,cutE,Nat.sub_zero,slope,slope,top_deriv (ho i),top_deriv (ho 0)]
  | @cons W P d hd hw _ ih =>
    let z := fun i => plug (P i) (y i)
    have he (i) : x i=link (W i) (z i) := hx i
    have hv (i) : d+span (P i)=j := by
      have hh := hs i
      simpa only [span,hd] using hh
    have ht (i) : (z i).order=a-d := by
      have hh := ho i
      rw [he,order_link,hd] at hh
      omega
    have hj : d≤j := by have := hv 0;omega
    have h₀ := frame_lower hc hn ht he hw hp
    have h₁ := ih ht (fun i => by have := hv i;omega) (by omega : 2*(j-d)<a-d)
      (fun _ => rfl) h₀
    exact frame_upper hc hn ho he hw hp hd hj ha h₁ rfl

end StanleyM3.Cross
