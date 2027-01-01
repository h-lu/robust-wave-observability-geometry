module

public import Solution.MovingOrigin

/-! Ray coordinates of an endpoint and the travel parameter of the direct comparison point. -/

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


namespace Waves.Tube

variable (T : Tube d)
def tracePoint (a : Base d) := ((a.1,T.back a),T.span a)
def later (a : Base d) (t : ℝ) := ((a.1,T.back a),T.span a + (t-a.2.1))
theorem tracePoint_reg : Sm T.tracePoint :=
  (contDiff_fst.prodMk T.back_reg).prodMk T.span_reg
theorem later_reg : Sm (fun b : Base d × ℝ ↦ T.later b.1 b.2) :=
  (contDiff_fst.fst.prodMk (T.back_reg.comp contDiff_fst)).prodMk
    ((T.span_reg.comp contDiff_fst).add (contDiff_snd.sub contDiff_fst.snd.fst))
theorem later_self (a : Base d) : T.later a a.2.1 = T.tracePoint a := by
  simp only [later,tracePoint,sub_self,add_zero]
theorem later_norm (a : Base d) (t : ℝ) :
    ‖T.later a t - T.tracePoint a‖ = |t-a.2.1| := by
  simp [later,tracePoint,Prod.norm_def]

end Waves.Tube

namespace Optics
variable {ρ : Vec d → ℝ} {σ : ℝ} {L : Lens B p z.2 v ρ σ} {T : Tube d}
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B) (H : Fit L T)
include hB H

theorem Fit.base : T.tracePoint (v,z) = ((v,z),0) := by
  rw [Tube.tracePoint,(H.first hB).1,(H.first hB).2]

theorem Fit.tends : Tendsto T.tracePoint (𝓝 (v,z)) (𝓝 ((v,z),(0:ℝ))) := by
  rw [←H.base hB]
  exact T.tracePoint_reg.continuous.continuousAt

theorem Fit.reset :
    ∀ᶠ a in 𝓝 (v,z), T.flow (T.tracePoint a) = a.2 ∧
      (T.back a).1 + T.span a = a.2.1 ∧ ρ (T.back a).2 = 0 :=
  (H.invert hB).mono fun _ h ↦ ⟨h.1,h.2.1,h.2.2.1⟩

theorem Fit.slope (g : Site d → ℝ) (hg : Sm g) :
    ∀ᶠ a in 𝓝 (v,z), Layer.δ (0,1) (g ∘ T.flow) (T.tracePoint a) =
      fderiv ℝ g a.2 (nullV (L.velocity (a.1,a.2.2))) := by
  filter_upwards [H.invert hB] with a ha
  have hd := (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ ha.2.2.2
  rw [ha.1] at hd
  exact (Vertical.last_deriv (hg.comp T.flow_reg) _ _).unique
    hd

end Optics

end Rays

end RobustWave
