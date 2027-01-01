module

public import Solution.BeamData
public import Solution.FlatCovariant

/-! Unrestricted directional derivative tests for polynomially bounded and rapidly small local jets. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Waves

open Layer Real Metric Lorentz.Repair
open Packet (word word_nil word_cons word_reg)
variable {d m n : ℕ} {u v z y : Site d} {T S : Tube d} {D : Beam d} {w : List (Site d)}
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {ι : Type*} {R : Scale ι} {W : Weight R} {Z : Track d (Vec d) W}
  {A : ι → Beam d} {f g : ι → Site d → ℝ} {e : ℤ} {c : Bool}


theorem word_criterion (hf : Z.smooth f)
    (h : ∀ w : List (Site d), Grade W e c (fun i ↦ word w (f i) (Z.atPt i))) :
    Jets Z e c f := by
  intro m
  induction m generalizing f with
  | zero => exact ⟨hf,h []⟩
  | succ m ih =>
    refine Bound.grow hf (h []) fun v ↦ ih ?_ fun w ↦ ?_
    · filter_upwards [hf,Z.source] with i h₁ h₂
      exact h₁.dir h₂ v
    · simpa only [word,List.foldr_append,List.foldr_cons,List.foldr_nil] using!
        h (w ++ [v])

theorem word_poly (hf : ∀ i, Sm (f i))
    (h : ∀ w : List (Site d), Poly R (fun i ↦ word w (f i) (Z.atPt i))) :
    Jets Z 0 false f :=
  word_criterion (Eventually.of_forall fun i ↦ StarFront.Kernel.local_flat (hf i) _)
    (fun w ↦ Grade.plain (h w) W)

theorem word_vanish {f : Site d → ℝ} (h : f =ᶠ[𝓝 z] 0) (w : List (Site d)) :
    word w f z = 0 :=
  (Packet.word_congr h w).eq_of_nhds.trans (congrFun (Packet.word_of_zero w) _)

namespace Beam

theorem outside {D : Beam d} (h : 1 < ‖(T.place D.knobs D.ξ D.center z).2.2‖) :
    D.wave T =ᶠ[𝓝 z] 0 ∧ D.err T =ᶠ[𝓝 z] 0 := by
  have hh := continuousAt_const.eventually_lt
    ((T.place_reg D.knobs D.ξ D.center).continuous.snd.snd.norm.continuousAt) h
  refine ⟨hh.mono (fun _ h ↦ T.field_support h ..),?_⟩
  filter_upwards [hh] with x hx
  change _ * T.res (T.amp (T.order D.K)) (T.place D.knobs D.ξ D.center x) = 0
  rw [T.res_narrow (T.amp_narrow _) _ hx,mul_zero]

end Beam

end Rays.Waves

end RobustWave
