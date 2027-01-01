module

public import Solution.WallCoordinates

/-! A spatial Hessian comparison with the exact wall quantifier in the statement. -/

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
variable {ρ σ : Vec d → ℝ} {q : X}


variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB
theorem curvature_transport (h : x ∈ (changeChart q p).source)
    (hρ : Sm ρ) (he : σ =ᶠ[𝓝 x] ρ ∘ changeChart (d:=d) q p) (v : Vec d) :
    spaceHess B q x σ v v =
      spaceHess B p (changeChart q p x) ρ (fderiv ℝ (changeChart q p) x v)
        (fderiv ℝ (changeChart q p) x v) := by
  let T := changeChart (d:=d) q p
  have ht : ContDiffAt ℝ 2 T x := (changeChart_smooth h).of_le (by simp)
  have hf : ContDiffAt ℝ 2 ρ (T x) := hρ.contDiffAt.of_le (by simp)
  have hd : fderiv ℝ σ =ᶠ[𝓝 x] fderiv ℝ (ρ ∘ T) := he.fderiv
  rw [spaceHess,hd.fderiv_eq,←c2_second (hf.comp x ht),c2_chain hf ht,
    c2_second hf,c2_second ht,he.fderiv_eq,fderiv_comp x (hf.differentiableAt (by norm_num))
      (ht.differentiableAt (by norm_num)),ContinuousLinearMap.comp_apply,hB.gamma_change h]
  simp only [spaceHess,T,map_add]
  abel

theorem Boundary.curved_at (hw : WeakWall B)
    (hq : q ∈ (chartAt (Vec d) p).source) (h : Boundary B p ρ (chartAt (Vec d) p q))
    (hv : fderiv ℝ ρ (chartAt (Vec d) p q) v = 0) :
    0 ≤ spaceHess B p (chartAt (Vec d) p q) ρ v v := by
  have hm := h.wall
  rw [(chartAt (Vec d) p).left_inv hq] at hm
  obtain ⟨σ,hσ,he⟩ := h.transfer hq
  have hn := changeChart_source hq
  obtain ⟨w,rfl⟩ := (changeChart_bijective hn).2 v
  rw [←changeChart_center q p] at hv ⊢
  rw [←curvature_transport hB hn h.2.1 he]
  by_cases hh : w = 0
  · simp [hh,spaceHess,gamma_eq]
  have ht : fderiv ℝ σ (chartAt (Vec d) q q) w = 0 := by
    rw [he.fderiv_eq,fderiv_comp _ (h.2.1.differentiable (by simp) _)
      ((changeChart_smooth hn).differentiableAt (by simp)),ContinuousLinearMap.comp_apply,hv]
  rw [←spaceHess_product B q (hσ.1.contDiffAt.of_le (by simp))]
  exact hw q hm σ hσ w hh ht

theorem Boundary.curved (hw : WeakWall B) (h : Boundary B p ρ x)
    (hv : fderiv ℝ ρ x v = 0) : 0 ≤ spaceHess B p x ρ v v := by
  let c := chartAt (Vec d) p
  have hh := c.map_target h.1
  have he := c.right_inv h.1
  have hm := Boundary.curved_at (v:=v) hB hw hh (by rwa [he]) (by rwa [he]) (ρ:=ρ)
  rwa [he] at hm

end Rays

end RobustWave
