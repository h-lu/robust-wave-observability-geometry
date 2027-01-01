module

public import Solution.RepairScope

/-! Verification of the exact Dirichlet correction hypotheses along every band test, including the permitted exterior thickness. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p : X} {x y u v w : Vec d} {s t : ℝ}

open Real Lorentz.Repair
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {b l a μ k σ : ℝ} {j : ℕ} {q : ℝ × X} {g : ℝ × X → ℝ}
  {E : Set (ℝ × X)} {o : X} {stat : Prop} {G : Front B b E o stat}
variable {ι : Type} {R : Scale ι} {W : Weight R} {T : Track d X W}
  {D L M N : ι → ℝ} {c : Bool} {e : ℤ}
open Divide Optics Waves
open scoped Classical
open Select (ColumnIndex)
variable {r : X → ℝ} {A : MassLaw d X} {f : ℝ × X → ℝ}
  {z z₁ z₂ : Site d} {n m w : ℕ} {J₀ : ℝ} {p₀ : Fuel} {q₀ q₁ : ℝ × X}
open Packet
variable {F : ι → Fuel} {Z : ι → ℝ × X} {J₁ : ι → ℝ}
  {Y : ι → Site d} {L₁ : ι → Site n} {U : Depot G r A}
  {V : Kit G r A n} {Q₀ : Anchor G} {H₀ : Family ι X} {u : ι → Coeff G r A}
  {y : Coeff G r A} {j₀ : ℕ} {t₁ : ι → ℕ} {D₀ : Mode d n}
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]

namespace Scope
variable (S : Scope Q₀ r A)

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem input_lower (ht : Q₀.Test r T F) (hg : ∀ᶠ i in R.l, (F i).Good S.threshold)
    (hz : ∀ᶠ i in R.l, S.zone (F i) (T.atPt i)) :
    UnitAt W 0 (T.get (Q₀.score ∘ F)) := by
  rcases ht.thin.split (fun i ↦ (T.atPt i).2 ∈ B.D) with h|h
  · exact S.full ht ((h.and hz).mono fun _ hi ↦ ⟨⟨⟨hi.2.1.1,hi.1⟩,hi.2.2.1⟩,trivial⟩)
  apply UnitAt.lower W (ht.toRoute.price S.k)
  filter_upwards [h,hz,hg] with i hi he hg
  exact S.outside he hg (S.factor.outer _ hi)

omit [T2Space X] in
theorem input (ht : Q₀.Test r T F) (hg : ∀ᶠ i in R.l, (F i).Good S.threshold)
    (hz : ∀ᶠ i in R.l, S.zone (F i) (T.atPt i)) :
    Dirichlet.Input B (fixed r) T (Q₀.field ∘ F) (Q₀.H ∘ F) (fun i ↦ A.atMass (F i).N) := by
  have ha := S.valid.field ht
  exact ⟨S.body,Local.of_reg S.factor.fixed_reg,(S.factor.positive_denom S.body _).ne',
    ha.field,S.valid.weight ht,ht.weighs,A.rates T ht.mass,ha.defect,S.input_lower ht hg hz⟩

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem track (hh : Passage R F (G.height ∘ Z))
    (hg : ∀ᶠ i in R.l, (F i).Good S.threshold)
    (hz : ∀ᶠ i in R.l, S.zone (F i) (Z i)) (ht : Tendsto Z R.l (𝓝 q)) :
    ∃ W : Weight R, ∃ T : Track d X W, T.atPt = Z ∧ T.limit = q ∧ Q₀.Test r T F := by
  have := hh.thin.live
  have hq : q.1 ∈ J G.top := isClosed_Icc.mem_of_tendsto
    (continuous_fst.continuousAt.tendsto.comp ht) (hz.mono fun _ hi ↦ hi.1.1)
  have ha := (tendsto_inv_atTop_zero.comp R.large).neg
  rw [neg_zero] at ha
  have hr : 0 ≤ r q.2 := le_of_tendsto_of_tendsto ha (S.factor.fixed_reg.continuous.continuousAt.tendsto.comp
      ht) ((hz.and hh.scale).mono fun i hi ↦ by
        simp only [Function.comp_apply,hi.2]
        exact S.aperture hi.1)
  have hd := hz.mono fun _ hi ↦ hi.2.1
  let W : Weight R := ⟨fun i ↦ Q₀.H (F i) (Z i),hd.mono fun i hi ↦ Q₀.pos (F i) hi⟩
  let T : Track d X W := ⟨Z,q,ht⟩
  have hp : Journey R F (G.level ∘ Z) := by
    apply hh.nearby
    filter_upwards [hd] with i hi
    have hl : G.height (Z i) ≤ G.level (Z i) := (Front.current hi).2.2.1
    have hu : G.level (Z i) ≤ G.height (Z i)+1 := (Front.current hi).2.2.2
    simp only [Function.comp_apply]
    exact ⟨(Front.level_gt hi).le,by linarith [G.height_one (Z i)],by linarith [G.height_one (Z i)]⟩
  refine ⟨W,T,rfl,rfl,⟨hp,hd⟩,⟨hq,?_⟩,hg.mono (fun i hi ↦
    (F i).good_down hi (le_max_right ..)),hz.mono (fun _ hi ↦ hi.2.2.shrink hi.2.1
    (le_max_right ..)),EventuallyEq.rfl⟩
  by_contra hn
  exact (S.factor.outer _ hn).not_ge hr

end Scope

end Rays

end RobustWave
