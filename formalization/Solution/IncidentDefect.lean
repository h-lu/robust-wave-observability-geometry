module

public import Solution.PanelTrace
public import Solution.VaryingFields

/-! The direct field and the reflected difference solve the same scalar equation up to a rapidly decreasing error. -/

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
open Divide Optics Waves Lorentz.Repair
open scoped Classical
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {r : X → ℝ} {f : ℝ × X → ℝ} {A : MassLaw d X}
  {a b z : Site d} {ξ : Vec d} {u₀ : ℝ × X} {D : Beam d}

namespace Scene
variable (C : Scene B r f A)
open Measurement
open Select (ColumnIndex)
namespace Panel
variable {C} (P : C.Panel) {k m σ τ : ℝ} {i : ColumnIndex d} {w₀ : Bool}
  {g h : Site d → ℝ} {q : ℝ × X} {a₀ : Guide.Setup d}

variable {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d X W}
  {Y : ι → Guide.Setup d} {I : ι → ColumnIndex d} {S L : ι → ℝ} {c : Bool}
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]


variable {D₀ : ι → Beam d}

theorem raw_error (hB : Admissible B)
    (hd : Waves.Range R D₀) (hp : T.limit.2 ∈ (chartAt (Vec d) C.p).source)
    (hs : ∀ᶠ j in R.l, C.AtLabel (D₀ j).ξ (coord C.p (T.atPt j))) :
    Jets T 0 true (fun j ↦ defect B (C.raw (D₀ j) ∘ coord C.p) (A.atMass (D₀ j).mass)) := by
  have hf := hd.physical (M:=A) (T:=C.T) hB hp (hs.mono fun _ h ↦ h.direct)
  by_cases hw : C.wall
  · have hg := hd.physical (M:=A) (T:=C.S) hB hp (hs.mono fun _ h ↦ h.reflected)
    apply (hf.sub hg).congr
    filter_upwards [(hd.coordinate C.T T hp).reg,(hd.coordinate C.S T hp).reg] with j ha hb
    filter_upwards [ha.eventually_nhds,hb.eventually_nhds] with q h₁ h₂
    rw [Scene.raw,ite_eq_left hw]
    exact (Local.sub_defect h₁ h₂ B _).symm
  simpa only [Scene.raw,ite_eq_right hw] using hf

structure Train (T : Track d X W) (Y : ι → Guide.Setup d) (S : ι → ℝ) : Prop where
  thin : Packet.Thin R
  valid : ∀ᶠ j in R.l, P.Exposure (Y j) (S j)
  covered : ∀ᶠ j in R.l, T.atPt j ∈ P.outer
  growth : ∀ᶠ j in R.l, R.ρ j ≤ (Y j).k
  speed : Poly R (fun j ↦ (Y j).k)
  time : Poly R S

namespace Train
variable {P} (hT : P.Train T Y S)
include hT

theorem limit : T.limit ∈ P.outer := by
  have := hT.thin.live
  exact P.compact.isClosed.mem_of_tendsto T.tend hT.covered

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem range : Waves.Range R (fun j ↦ P.ray w₀ (I j) (Y j)) :=
  P.G.range _ (hT.valid.mono fun _ h ↦ h.good) hT.growth hT.speed

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem mass : Poly R (fun j ↦ (Y j).m) :=
  hT.speed.mono (hT.valid.mono fun _ h ↦ h.good.mass.trans (le_abs_self _))

theorem column :
    Jets T 0 false (fun j ↦ P.column w₀ (I j) (Y j) (S j)) := by
  let Z := T.chart hT.limit.1
  have hn := Packet.clip_scales Z (ContinuousLinearMap.id ℝ (Site d))
    (fun j ↦ (Y j).z) hT.time
  have hd := (C.divided_jets hT.thin (hT.range (w₀:=w₀) (I:=I))).jets Z
  apply (hn.mul hd).from_chart.congr
  filter_upwards [hT.covered] with j hj
  exact (post_patch (C:=C) hj.1).symm

end Train

end Panel
end Scene

end Rays

end RobustWave
