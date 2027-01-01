module

public import Solution.MatchingSignal
public import Solution.FrameAxes
public import Solution.LorentzHessian

/-! The stationary frame measures spatial derivatives on time slices, with commuting mixed entries. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer Rays Rays.Divide
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X]
  {hB : Admissible B} {p q : X}
local notation "V" => Vec (d+1)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Nice" => ContMDiff Iₘ Iᵣ ∞
local notation "cₚ" => chartAt (Vec (d+1)) p
variable {f g u v R : Vec (d+1) → ℝ} {x y z : Vec (d+1)} {a b r : X → ℝ}
  {P : Model (d+1)} {k : ℕ}
open Lorentz.Repair Measurement
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Reg" => ContMDiff Iₛ Iᵣ ∞
variable {a₁ b₁ u₁ : ℝ × X → ℝ} {t l N : ℝ} {m : ℕ} {L : Directions (d+1) m}
  {F : Measurement.Frame (d+1) m} {ρ : Vec (d+1) → ℝ}


structure Static (F : Measurement.Frame (d+1) m) (L : Directions (d+1) m) : Prop where
  time : ∀ z, F.vec none z = (1,0)
  space : ∀ i z, F.vec (some i) z = (0,L.D i z.2)

def spanDirs (A : Ortho.Basis B p x ρ) (E : Vec m →ₗᵢ[ℝ] V) : Directions (d+1) m where
  D i y := A.F y (E (axis i))
  reg _ := A.reg.clm_apply contDiff_const

omit [IsManifold Iₘ ∞ X] in
theorem basis_static (A : Ortho.Basis B p x ρ) (E : Vec m →ₗᵢ[ℝ] V) :
    Static (A.measure E) (spanDirs A E) := by
  refine ⟨fun z ↦ ?_,fun _ _ ↦ rfl⟩
  change ((1:ℝ),A.F z.2 (E 0)) = _
  rw [map_zero,map_zero]

omit [MeasurableSpace X]
namespace Static
variable (h : Static F L) (ha : ContMDiff (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,Vec (d+1))) 𝓘(ℝ,ℝ) ∞ a₁) (hy : y ∈ (chartAt (Vec (d+1)) p).target)
include h

theorem space_diff {H : Site (d+1) → ℝ} (hh : SmAt H (t,y)) (i : Fin m) :
    Measurement.diff (F.vec (some i)) H (t,y) = L.act i (fun x ↦ H (t,x)) y := by
  have he := (hh.differentiableAt (by simp)).hasFDerivAt.comp y
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) t y)
  exact (show _ = fderiv ℝ H (t,y) (0,L.D i y) by rw [Measurement.diff,δ,h.space]).trans
    (DFunLike.congr_fun he.fderiv _).symm

include ha hy

theorem time_eq : Measurement.diff (F.vec none) (localField (d:=d+1) p a₁) =ᶠ[𝓝 (t,y)]
    localField (d:=d+1) p (dt a₁) := by
  filter_upwards [continuousAt_snd.eventually ((cₚ).open_target.eventually_mem hy)] with z hz
  rw [Measurement.diff,δ,h.time]
  exact (dt_at_coord ha hz z.1).symm

theorem space_eq (i) : Measurement.diff (F.vec (some i)) (localField (d:=d+1) p a₁) (t,y) =
    L.act i (page p a₁ t) y :=
  h.space_diff (H:=localField (d:=d+1) p a₁) (decoded_smooth ha hy) i

theorem time_space (i) : Measurement.diff (F.vec none) (Measurement.diff (F.vec (some i)) (localField (d:=d+1) p a₁)) (t,y) =
    L.act i (page p (dt a₁) t) y := by
  let H := Measurement.diff (F.vec (some i)) (localField (d:=d+1) p a₁)
  have hh : SmAt H (t,y) :=
    ((decoded_smooth ha (r:=(t,y)) hy).fderiv_right (by simp)).clm_apply
      ((F.smooth _).contDiffAt)
  have he := (hh.differentiableAt (by simp)).hasFDerivAt.comp t
    (hasFDerivAt_prodMk_left (𝕜:=ℝ) t y)
  have hs : (fun t ↦ H (t,y)) = fun t ↦ spatialDiff p a₁ (t,y) (L.D i y) :=
    funext fun _ ↦ h.space_eq ha hy i
  rw [Measurement.diff,δ,h.time]
  exact he.hasDerivAt.unique (by rw [Function.comp_def,hs]; exact dt_spatialDiff ha hy t _)

theorem space_space (i j) : Measurement.diff (F.vec (some j))
    (Measurement.diff (F.vec (some i)) (localField p a₁)) (t,y) =
    L.act j (L.act i (page p a₁ t)) y := by
  have hh : SmAt (Measurement.diff (F.vec (some i)) (localField p a₁)) (t,y) :=
    ((decoded_smooth ha (r:=(t,y)) hy).fderiv_right (by simp)).clm_apply
      ((F.smooth _).contDiffAt)
  rw [h.space_diff hh]
  exact (L.act_germ (((cₚ).open_target.eventually_mem hy).mono
    (fun _ hw ↦ h.space_eq ha hw i)) j).eq_of_nhds

end Static

end Recovery

end RobustWave
