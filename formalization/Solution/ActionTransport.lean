module

public import Solution.RayTransport

/-! Two short geodesic constructions give identical energies on a neighborhood of each diagonal overlap. -/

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


namespace Flight
variable {A : Flight B p x} {a c : Phase d} {z : View d}


variable {q : X} {z₀ : Vec d} {A' : Flight B q y}
theorem Prepared.motion (h : A.Prepared z₀) :
    A.motion.V =ᶠ[𝓝 (z₀,0)] spray B p := by
  simpa only [initial] using (h.1 0 (left_mem_Icc.mpr zero_le_one)).2

variable [IsManifold (Iₑ d) ∞ X]
omit [MeasurableSpace X] in
theorem tangent_tend (hp : z₀ ∈ (changeChart p q).source) :
    Tendsto (tangentMapChart p q) (𝓝 (z₀,(0:Vec d))) (𝓝 (changeChart p q z₀,0)) := by
  have h := (lift_reg (a:=(z₀,0)) hp).continuousAt.tendsto
  simpa [tangentMapChart] using h

variable (hB : Admissible B)
include hB
theorem Prepared.trans (h : A.Prepared z₀) (hp : z₀ ∈ (changeChart p q).source)
    (h' : A'.Prepared (changeChart p q z₀)) :
    ∀ᶠ a in 𝓝 (z₀,(0:Vec d)),
      tangentMapChart p q (A.tr (a,1)) = A'.tr (tangentMapChart p q a,1) := by
  have hh : ∀ᶠ a in 𝓝 (z₀,(0:Vec d)), ∀ t ∈ Icc (0:ℝ) 1,
      A.pos (a,t) ∈ (changeChart p q).source ∧
      A'.motion.V (tangentMapChart p q (A.tr (a,t))) = spray B q (tangentMapChart p q (A.tr (a,t))) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have ht := A.regular.continuous.tendsto ((z₀,0),t)
    rw [h.still] at ht
    exact ((continuousAt_fst.tendsto.comp ht).eventually
      ((changeChart p q).open_source.mem_nhds hp)).and
        (((tangent_tend hp).comp ht).eventually h'.motion)
  filter_upwards [hh,h.1.near] with a ha hg
  have hd (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s ↦ tangentMapChart p q (A.tr (a,s)))
        (A'.motion.V (tangentMapChart p q (A.tr (a,t)))) t := by
    rw [(ha t ht).2]
    exact (hg t ht).overlap hB (ha t ht).1
  simpa only [initial] using! A'.motion.unique zero_le_one hd

theorem Prepared.map_aim (h : A.Prepared z₀) (hp : z₀ ∈ (changeChart p q).source)
    (h' : A'.Prepared (changeChart p q z₀)) :
    ∀ᶠ a in 𝓝 (z₀,z₀),
      tangentMapChart p q (A.aim a) = A'.aim (changeChart p q a.1,changeChart p q a.2) := by
  filter_upwards [h.2.2,h.tend.eventually (h.trans hB hp h'),
    ((tangent_tend hp).comp h.tend).eventually h'.2.1] with a ha ht he
  have hf : A'.endMap (tangentMapChart p q (A.aim a)) =
      (changeChart p q a.1,changeChart p q a.2) := by
    refine Prod.ext (congr_arg (changeChart p q) ha.fst) ?_
    change (A'.tr (tangentMapChart p q (A.aim a),1)).1 = _
    rw [←ht]
    exact congr_arg (changeChart p q) ha.last
  rw [←hf]
  exact he.symm

theorem Prepared.map_action (h : A.Prepared z₀) (hp : z₀ ∈ (changeChart p q).source)
    (h' : A'.Prepared (changeChart p q z₀)) :
    ∀ᶠ a in 𝓝 (z₀,z₀),
      A.action a = A'.action (changeChart p q a.1,changeChart p q a.2) := by
  filter_upwards [h.map_aim hB hp h', (continuousAt_fst.tendsto.comp h.tend).eventually
    ((changeChart p q).open_source.mem_nhds hp)] with a he ha
  unfold action kinetic
  rw [←he,form_change B (show (A.aim a).1 ∈ (changeChart p q).source from ha)]
  rfl

end Flight

end Rays

end RobustWave
