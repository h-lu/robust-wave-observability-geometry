module

public import Solution.FrameAxes

/-! Exact comparison with the physical metric. Dropping the normal direction subtracts one square. -/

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


theorem Iso.dot [IsManifold (Iₑ d) ∞ X] {F : Vec d →L[ℝ] Vec d}
    (hi : Iso B p x F) (hx : x ∈ (chartAt (Vec d) p).target) (l k : Vec d →L[ℝ] ℝ) :
    ⟪read F l,read F k⟫ = l (sharp B p x k) := by
  have he : gForm B p x (sharp B p x k) = k :=
    ContinuousLinearMap.ext (sharp_apply B hx k)
  have hh := hi.read_metric (sharp B p x k)
  rw [he] at hh
  rw [dual,hh]

def Basis.aligned (z : Site d) :=
  z.2 ∈ (chartAt (Vec d) p).target ∧ Iso B p z.2 (A.F z.2) ∧
    A.F z.2 A.axis.normal = unitOut B p ρ z.2

theorem Basis.near (h : Optics.Launch B p x v ρ) (t : ℝ) :
    ∀ᶠ z in 𝓝 (t,x), A.aligned z :=
  by
    filter_upwards [target_near (z:=(t,x)) h.center,continuousAt_snd.eventually A.metric]
      with z hz hu
    exact ⟨hz,hu⟩

variable [IsManifold (Iₑ d) ∞ X] [T2Space X]

theorem Basis.physical (ha : Local (d:=d) a z₀) (hb : Local (d:=d) b z₀)
    (hp : z₀.2 ∈ (chartAt (Vec d) p).source) (hh : A.aligned (coord p z₀)) :
    Lorentz.G B a b z₀ = form (A.full.first (localField p a) (coord p z₀))
      (A.full.first (localField p b) (coord p z₀)) := by
  rw [Lorentz.G,dot_chart ha hb B hp,ha.temporal hp,hb.temporal hp,form,
    A.all_space,A.all_space,hh.2.1.dot hh.1]
  unfold Basis.full
  rw [A.time,A.time]
  simp only [sharp,map_sum,map_smul,smul_eq_mul]
  rfl

theorem Basis.restrict (ha : Local (d:=d) a z₀) (hb : Local (d:=d) b z₀)
    (hp : z₀.2 ∈ (chartAt (Vec d) p).source) (hh : A.aligned (coord p z₀)) :
    Lorentz.G B a b z₀ = form (A.face.first (localField p a) (coord p z₀))
      (A.face.first (localField p b) (coord p z₀)) +
      Measurement.diff A.normal (localField p a) (coord p z₀) *
        Measurement.diff A.normal (localField p b) (coord p z₀) :=
  (A.physical ha hb hp hh).trans (A.split ..)

end Ortho

end Rays

end RobustWave
