module

public import Solution.LockedScene

/-! A moving unit direction with zero drift, and the actual phase label for any nearby unit direction. -/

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
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


structure Guide where
  dim : 2 ≤ d
  dir : Site d → Vec d
  unit : ∀ z, ‖dir z‖ = 1
  atOrigin : U.F C.o.2 (dir C.o) = C.v
  cont : ContinuousAt dir C.o
  light : ∀ᶠ z in 𝓝 C.o, fderiv ℝ C.F z (1,U.F z.2 (dir z)) = 0

theorem guide : Nonempty (C.Guide U) := by
  obtain ⟨g,hg,h⟩ := C.good.1.field hB C.launch.center
  let w (z : Site d) := g (z.2,fderiv ℝ C.F z)
  have he : w C.o = C.v := hg
  have ht : ContinuousAt (fun z : Site d ↦ (z.2,fderiv ℝ C.F z)) C.o :=
    continuousAt_snd.prodMk (C.smooth.continuous_fderiv (by simp)).continuousAt
  have hw : ContinuousAt w C.o :=
    h.self_of_nhds.1.continuousAt.tendsto.comp ht
  let D := fun z : Site d ↦ Ortho.read (U.F z.2) (gForm B C.p z.2 (w z))
  have hc : ContinuousAt D C.o := by
    have hc' (i : Fin d) : ContinuousAt (fun z ↦ D z i) C.o :=
      (((hB.form_smooth C.launch.center).continuousAt.comp continuousAt_snd).clm_apply hw).clm_apply
        ((U.reg.continuous.continuousAt.comp continuousAt_snd).clm_apply continuousAt_const)
    have hD : D = fun z ↦ ∑ i, D z i • axis i := funext fun _ ↦ (sum_axis _).symm
    rw [hD]
    exact tendsto_finsetSum _ fun i _ ↦ (hc' i).tendsto.smul tendsto_const_nhds
  have hh : ∀ᶠ z in 𝓝 C.o, ‖D z‖ = 1 ∧ U.F z.2 (D z) = w z ∧
      fderiv ℝ C.F z (1,w z) = 0 := by
    filter_upwards [ht.eventually h,continuousAt_snd.eventually U.metric] with z ha hb
    exact ⟨(sq_eq_one_iff (a:=‖D z‖)).mp ((hb.1.norm _).trans ha.2.1) |>.resolve_right
      (by linarith [norm_nonneg (D z)]),hb.1.read_metric _,ha.2.2⟩
  let D' (z) := if ‖D z‖ = 1 then D z else D C.o
  have hj : D' =ᶠ[𝓝 C.o] D := hh.mono fun _ h ↦ ite_eq_left h.1
  refine ⟨⟨hB.1,D',fun z ↦ ?_,?_,hc.congr hj.symm,?_⟩⟩
  · unfold D'; split
    · assumption
    exact hh.self_of_nhds.1
  · rw [hj.eq_of_nhds,hh.self_of_nhds.2.1,he]
  filter_upwards [hh,hj] with z ha hb
  rw [hb,ha.2.1]; exact ha.2.2

end Scene

end Rays

end RobustWave
