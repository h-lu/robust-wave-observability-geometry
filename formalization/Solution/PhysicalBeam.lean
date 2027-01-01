module

public import Solution.JetCharts

/-! Physical jet bounds and the rapid local defect at varying evaluation points. -/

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

namespace Waves
open Layer Lorentz.Repair
variable {z : Site d} {a b : ℝ × X → ℝ} {f g : Site d → ℝ} {P : Operator d} {T : Tube d}
    {r : ℝ × X} {ξ : Vec d}


variable [IsManifold (Iₑ d) ∞ X] [T2Space X]
variable {ι : Type*} {R : Scale ι} {W : Weight R} {Z : Track d X W} {A : ι → Beam d}
    {M : MassLaw d X}

def Patches (B : Body d X) (p : X) (M : MassLaw d X) (T : Tube d) :=
  {a : Base d | Represents B p M T a.1 a.2}

omit [MeasurableSpace X] [T2Space X] in
theorem Range.coordinate (h : Range R A) (T : Tube d) (Z : Track d X W)
    (hp : Z.limit.2 ∈ (chartAt (Vec d) p).source) :
    Jets Z 0 false (fun i ↦ (A i).wave T ∘ coord p) :=
  (h.field T (Z.chart hp)).from_chart

theorem Range.physical (h : Range R A) (hB : Admissible B)
    (hp : Z.limit.2 ∈ (chartAt (Vec d) p).source)
    (hh : ∀ᶠ i in R.l, ((A i).ξ,coord p (Z.atPt i)) ∈ interior (Patches B p M T)) :
    Jets Z 0 true (fun i ↦ defect B ((A i).wave T ∘ coord p) (M.atMass (A i).mass)) := by
  apply (h.source T (Z.chart hp)).from_chart.congr
  filter_upwards [Z.tend.eventually (patch hp),hh,h.valid] with i hi hq hv
  have hc : ContinuousAt (fun r : ℝ × X ↦ ((A i).ξ,coord (d:=d) p r)) (Z.atPt i) :=
    continuousAt_const.prodMk (coord_regular hi).continuousAt
  filter_upwards [hc.eventually (mem_interior_iff_mem_nhds.mp hq),patch hi] with y hy hs
  exact (Represents.beam hy hB hv hs).symm

theorem Range.scaled (h : Range R A) (hB : Admissible B)
    (hp : Z.limit.2 ∈ (chartAt (Vec d) p).source)
    (hh : ∀ᶠ i in R.l, ((A i).ξ,coord p (Z.atPt i)) ∈ interior (Patches B p M T))
    {u : ι → ℝ} (hu : Grade W 1 false u) :
    Jets Z 1 true (fun i ↦ defect B (u i • ((A i).wave T ∘ coord p)) (M.atMass (A i).mass)) := by
  have hh' := (Jets.parameter Z hu).mul (h.physical hB hp hh)
  apply hh'.congr
  filter_upwards [(h.coordinate T Z hp).reg] with i hi
  filter_upwards [hi.eventually_nhds] with z hz
  have hw := Local.scale_wave hz B (u i)
  simp only [defect,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,hw]
  ring

end Waves

end Rays

end RobustWave
