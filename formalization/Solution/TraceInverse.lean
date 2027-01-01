module

public import Solution.VerticalMax

/-! Precise positions, labels and velocities in a neighborhood of the source. -/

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

open Waves Layer
namespace Optics
variable {z : Site d} {ρ : Vec d → ℝ} {σ : ℝ} {L : Lens B p z.2 v ρ σ} {T : Tube d}
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B) (H : Fit L T)
include hB H

theorem Fit.invert :
    ∀ᶠ a in 𝓝 (v,z), T.flow ((a.1,T.back a),T.span a) = a.2 ∧
      (T.back a).1 + T.span a = a.2.1 ∧ ρ (T.back a).2 = 0 ∧
      HasDerivAt (fun s ↦ T.flow ((a.1,T.back a),s))
        (nullV (L.velocity (a.1,a.2.2))) (T.span a) := by
  have ht : Tendsto (fun b : Base d ↦ (b.1,b.2.2)) (𝓝 (v,z)) (𝓝 (v,z.2)) :=
    continuousAt_fst.prodMk_nhds continuousAt_snd.snd
  filter_upwards [ht.eventually H.read,ht.eventually (L.root_near hB),
    ht.eventually (H.along hB),ht.eventually ((L.info_tends hB).eventually (L.travel hB))]
    with ⟨w,t,y⟩ ha hr hh hv
  specialize ha t
  specialize hh t
  dsimp only at ha hr hh hv ⊢
  rw [ha.2.1]
  refine ⟨?_,by rw [ha.1]; simp,by rw [ha.1]; exact hr.2.2,?_⟩
  · change T.ray _ _ _ = _
    rw [hh.self_of_nhds.1,sub_add_cancel]
    exact Prod.ext rfl hr.2.1
  exact (((hasDerivAt_id' _).const_add (t-(L.root (w,y)).2)).prodMk hv.1).congr_of_eventuallyEq
    (hh.mono fun _ hy ↦ hy.1)

theorem Fit.first :
    T.back (v,z) = z ∧ T.span (v,z) = 0 := by
  have he := H.read.self_of_nhds z.1
  simp only [show L.root (v,z.2) = (z.2,0) from L.read_zero hB,sub_zero,Prod.mk.eta] at he
  exact ⟨he.1,he.2.1⟩

omit hB in
theorem Fit.initial :
    ∀ᶠ b in 𝓝 (v,z), T.flow (b,0) = b.2 := by
  have ht : Tendsto (fun b : Base d ↦ (b.1,b.2.2,(0:ℝ)))
      (𝓝 (v,z)) (𝓝 (v,z.2,(0:ℝ))) :=
    continuousAt_fst.prodMk_nhds (continuousAt_snd.snd.prodMk_nhds tendsto_const_nhds)
  filter_upwards [ht.eventually H.walk] with ⟨w,t,y⟩ hw
  simpa only [add_zero,L.pos_zero] using hw t

theorem Fit.velocity :
    ∀ᶠ a in 𝓝 ((v,z),(0:ℝ)),
      HasDerivAt (fun t ↦ T.flow (a.1,t))
        (nullV (L.speed (a.1.1,a.1.2.2,a.2))) a.2 := by
  have ht : Tendsto (fun a : Base d × ℝ ↦ (a.1.1,a.1.2.2,a.2))
      (𝓝 ((v,z),(0:ℝ))) (𝓝 (v,z.2,(0:ℝ))) :=
    continuousAt_fst.fst.prodMk_nhds (continuousAt_fst.snd.snd.prodMk_nhds continuousAt_snd)
  filter_upwards [ht.eventually H.walk.eventually_nhds,ht.eventually (L.travel hB)]
    with ⟨⟨w,u,y⟩,s⟩ hw hv
  have hh : Tendsto (fun t ↦ (w,y,t)) (𝓝 s) (𝓝 (w,y,s)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  exact (((hasDerivAt_id' s).const_add u).prodMk hv.1).congr_of_eventuallyEq
    ((hh.eventually hw).mono fun _ h ↦ h u)

end Optics

end Rays

end RobustWave
