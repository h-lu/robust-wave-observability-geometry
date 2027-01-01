module

public import Solution.TraceCollapse

/-! The four full-frame generators agree with the physical generators in the chart, through the derivatives of the Lorentz square. -/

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

namespace Ortho
variable {n : ℕ} {ρ : Vec d → ℝ} {G : Vec d →L[ℝ] Vec d →L[ℝ] ℝ}
  {U : Fin n → Vec d} {V : Fin n → Vec d → Vec d}
open Layer Measurement Lorentz.Repair
open Select (form pairing)
variable (A : Basis B p x ρ) (E : Vec n →ₗᵢ[ℝ] Vec d)
variable {a b : ℝ × X → ℝ} {f g : Site d → ℝ} {z : Site d} {z₀ : ℝ × X}


variable [IsManifold (Iₑ d) ∞ X] [T2Space X]

theorem Basis.chart_square (ha : Local (d:=d) a z₀) (hp : z₀.2 ∈ (chartAt (Vec d) p).source)
    (hu : ∀ᶠ y in 𝓝 (coord p z₀), A.aligned y) :
    localField p (Lorentz.Repair.Q B a) =ᶠ[𝓝 (coord p z₀)]
      A.full.square (localField p a) := by
  have ht := (decode_regular (z:=coord p z₀) ((chartAt (Vec d) p).map_source hp)).continuousAt.tendsto
  rw [decode_coord hp] at ht
  filter_upwards [hu,ht.eventually ha.eventually_nhds] with y hy hz
  have hb : (decode p y).2 ∈ (chartAt (Vec d) p).source := (chartAt _ _).map_target hy.1
  have hh : A.aligned (coord p (decode p y)) := by rwa [coord_decode hy.1]
  have he := A.physical hz hz hb hh
  rw [coord_decode hy.1] at he
  exact he

theorem Basis.identities (hB : Admissible B) (ha : Local (d:=d) a z₀)
    (hp : z₀.2 ∈ (chartAt (Vec d) p).source) (hu : ∀ᶠ y in 𝓝 (coord p z₀), A.aligned y) :
    let f := localField p a
    let z := coord p z₀
    f z = a z₀ ∧ A.full.square f z = Q B a z₀ ∧
    A.full.mix f (A.full.square f) z = S B a z₀ ∧
    A.full.square (A.full.square f) z = Z B a z₀ := by
  have hq := ha.quad hB
  have he := A.chart_square ha hp hu
  have hu' := hu.self_of_nhds
  refine ⟨congr_arg a (decode_coord hp),(A.physical ha ha hp hu').symm,?_,?_⟩
  · dsimp only [Measurement.Frame.mix,S]
    rw [A.physical ha hq hp hu',(A.full.first_congr he).eq_of_nhds]
  dsimp only [Z]
  rw [A.physical hq hq hp hu',(A.full.first_congr he).eq_of_nhds]
  rfl

end Ortho

end Rays

end RobustWave
