module

public import Solution.TracePoint

/-! A uniform loss in the face value along straightened direct travel, with a prescribed linear error. -/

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
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


def drift (a : Base d) := fderiv ℝ C.F a.2 (nullV (C.L.velocity (a.1,a.2.2)))

theorem loss :
    ∃ c > (0:ℝ), ∀ᶠ b in 𝓝 ((C.v,C.o),C.o.1),
      C.F (C.T.flow (C.T.later b.1 b.2)) ≤
        C.F b.1.2 + |C.drift b.1| - c*(b.2-b.1.2.1)^2 := by
  have h : Layer.δ (0,1) (Layer.δ (0,1) (C.F ∘ C.T.flow)) ((C.v,C.o),0) < 0 := by
    rw [C.forward.toFit.acceleration hB C.F C.smooth,C.L.direct hB C.sign]
    exact C.good.2
  obtain ⟨c,hc,hh⟩ := Vertical.moving (C.smooth.comp C.T.flow_reg) h
  have ht : Tendsto (fun b : Base d × ℝ ↦ b.2 - b.1.2.1)
      (𝓝 ((C.v,C.o),C.o.1)) (𝓝 0) := by
    simpa only [sub_self] using! (continuousAt_snd (p:=((C.v,C.o),C.o.1))).tendsto.sub
      continuousAt_fst.snd.fst.tendsto
  have hm := ((C.forward.toFit.tends hB).comp
    (continuousAt_fst (p:=((C.v,C.o),C.o.1))).tendsto).prodMk_nhds ht
  refine ⟨c,hc,?_⟩
  filter_upwards [hm.eventually hh,continuousAt_fst.eventually (C.forward.toFit.slope hB _ C.smooth),
    continuousAt_fst.eventually (C.forward.toFit.reset hB),
    ht.abs.eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1))]
    with b hb hd he ha
  dsimp only [Function.comp_apply] at hb
  rw [hd,he.1] at hb
  apply hb.trans
  refine sub_le_sub (add_le_add le_rfl ?_) le_rfl
  have hw := le_abs_self ((b.2-b.1.2.1) * C.drift b.1)
  rw [abs_mul] at hw
  exact hw.trans (mul_le_of_le_one_left (abs_nonneg _) ha.le)

end Scene

end Rays

end RobustWave
