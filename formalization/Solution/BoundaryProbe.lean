module

public import Solution.AnchorControl
public import Solution.JetNorms

/-! A diverging test of the score near the wall, from either side, with its precise limiting point. -/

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


structure BoundaryProbe (Q₀ : Anchor G) (r : X → ℝ) (R : Scale ι)
    (F : ι → Fuel) (Z : ι → ℝ × X) (q : ℝ × X) : Prop where
  pass : Passage R F (G.height ∘ Z)
  good : ∀ᶠ i in R.l, (F i).Good Q₀.threshold
  time : ∀ᶠ i in R.l, (Z i).1 ∈ J G.top
  depth : ∀ᶠ i in R.l, 0 < G.depth (Z i)
  wall : Rapid R (fun i ↦ r (Z i).2)
  tend : Tendsto Z R.l (𝓝 q)
  physical : q ∈ cylinder B (J G.top)

theorem make_test (hh : Journey R F (G.level ∘ Z))
    (hg : ∀ᶠ i in R.l, (F i).Good Q₀.threshold)
    (hd : ∀ᶠ i in R.l, 0 < G.depth (Z i)) (hw : Rapid R (fun i ↦ r (Z i).2))
    (hz : Tendsto Z R.l (𝓝 q)) (hq : q ∈ cylinder B (J G.top)) :
    ∃ W : Weight R, ∃ T : Track d X W, T.atPt = Z ∧ Q₀.Test r T F := by
  let W : Weight R := ⟨fun i ↦ Q₀.H (F i) (Z i),hd.mono fun i hi ↦ Q₀.pos (F i) hi⟩
  let T : Track d X W := ⟨Z,q,hz⟩
  have hr : Route G T F := ⟨hh,hd⟩
  refine ⟨W,T,rfl,hr,hq,hg,hr.apron _ (hw.mono ?_),EventuallyEq.rfl⟩
  filter_upwards with i
  change |min (r (Z i).2) 0| ≤ _
  rcases le_total (r (Z i).2) 0 with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,abs_zero]
  exact abs_nonneg _

namespace BoundaryProbe
variable (h : BoundaryProbe Q₀ r R F Z q)
include h

theorem test : ∃ W : Weight R, ∃ T : Track d X W, T.atPt = Z ∧ Q₀.Test r T F := by
  apply make_test _ h.good h.depth h.wall h.tend h.physical
  apply h.pass.nearby
  filter_upwards [h.depth] with i hi
  have hl : G.height (Z i) ≤ G.level (Z i) := (Front.current hi).2.2.1
  have hu : G.level (Z i) ≤ G.height (Z i)+1 := (Front.current hi).2.2.2
  simp only [Function.comp_apply]
  exact ⟨(Front.level_gt hi).le,by linarith [G.height_one (Z i)],by linarith [G.height_one (Z i)]⟩

variable [IsManifold (Iₑ d) ∞ X] (hq : q ∈ U.P.inner)
include hq

theorem center : Tendsto (U.atChart ∘ Z) R.l (𝓝 (U.atChart q)) :=
  (coord_regular (z:=q) hq.1).continuousAt.tendsto.comp h.tend

theorem enters : ∀ᶠ i in R.l, Z i ∈ U.P.inner :=
  h.tend.eventually (U.P.interior.eventually_mem hq)

theorem fits (hc : CloseBy R Y (U.atChart ∘ Z)) :
    ∀ᶠ i in R.l, Y i ∈ closedBall U.C.o U.P.rad := Depot.fits (h.enters hq) hc

theorem on_wall (hc : CloseBy R Y (U.atChart ∘ Z)) :
    Rapid R (fun i ↦ r (U.fromChart (Y i)).2) := by
  have hh := hc.map (h.center hq) (g:=fun z ↦ U.C.H z.2)
    (U.C.profile.reg.comp contDiff_snd).contDiffAt
  have he : Rapid R ((fun i ↦ r (U.fromChart (Y i)).2) - fun i ↦ r (Z i).2) := by
    apply Rapid.mono hh
    filter_upwards [h.enters hq,h.fits hq hc] with i hi hi'
    simp only [Pi.sub_apply,Function.comp_apply,Depot.atChart,Real.dist_eq,abs_abs,
      Depot.factor_local hi',U.P.factor_eq (U.P.inner_outer hi),le_refl]
  simpa only [sub_add_cancel] using he.add h.wall

end BoundaryProbe

end Rays

end RobustWave
