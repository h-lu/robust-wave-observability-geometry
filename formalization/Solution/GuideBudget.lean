module

public import Solution.GuideJets
public import Solution.TangentControl

/-! The interpolation cost of the shrinking angular pencil fits the scaled jet error. -/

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
variable (U : Ortho.Basis B C.p C.o.2 C.ρ)
open Select (Pencil RayIndex ToneIndex ColumnIndex)
namespace Guide
variable {C U} (G : C.Guide U) {k m : ℝ} {i : ColumnIndex d} {j : RayIndex d} {w₀ : Bool}


open Select Select.Screen

theorem affordable (d : ℕ) : ∀ᶠ k : ℝ in atTop,
    Screen.charge d (aperture k) ≤ k^9 ∧ Screen.charge d (aperture k) * (2*(k^10)⁻¹) ≤ 1/104 := by
  let D := number d * ((2+3*(d:ℝ))*800+number d*8)
  have hn : 0 ≤ number d := by unfold number; positivity
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop (208:ℝ)] with k hd hk
  have hp : 1 ≤ k := by linarith
  have he : 0 < k := by linarith
  have hr : Arc.recovery (aperture k) ≤ 80*k^8 := by
    rw [Arc.recovery,aperture_eq (by linarith),inv_pow,inv_inv,
      show (80:ℝ)*k^8 = 5*(2*k^2)^4 by ring]
    gcongr
    nlinarith
  have hu : Screen.charge d (aperture k) ≤ k^9 := by
    calc
      _ ≤ number d * ((2+3*(d:ℝ))*(10*(80*k^8*1))+number d*8*k^8) := by
        unfold Screen.charge Screen.cost liftCost
        have ha : number d*8 ≤ number d*8*k^8 :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp)
        gcongr
      _ = D*k^8 := by unfold D; ring
      _ ≤ k*k^8 := by gcongr
      _ = k^9 := by ring
  refine ⟨hu,(mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 2*(k^10)⁻¹)).trans ?_⟩
  rw [←mul_assoc,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ k^9)]

end Guide
end Scene

end Rays

end RobustWave
