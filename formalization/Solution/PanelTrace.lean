module

public import Solution.PanelColumn

/-! Restoring the defining function, and isolating the single incident branch away from the boundary. -/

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
open Select (ColumnIndex)
namespace Panel
variable {C} (P : C.Panel) {k m σ τ : ℝ} {i : ColumnIndex d} {w₀ : Bool}
  {g h : Site d → ℝ} {q : ℝ × X} {a₀ : Guide.Setup d}
variable [IsManifold (Iₑ d) ∞ X]


variable {P}

omit [IsManifold (Iₑ d) ∞ X] in
theorem local_column (hq : q ∈ P.outer) :
    localField C.p (P.column w₀ i a₀ σ) =ᶠ[𝓝 (coord C.p q)]
      nearBall a₀.z σ * C.divided (P.ray w₀ i a₀) := by
  filter_upwards [target_near (z:=coord C.p q) (P.target hq.2)] with z hz
  change wrap C.p _ (decode C.p z) = _
  have hp : (decode C.p z).2 ∈ (chartAt (Vec d) C.p).source := (chartAt _ _).map_target hz
  rw [wrap,ite_eq_left hp,coord_decode hz]

omit [IsManifold (Iₑ d) ∞ X] in
theorem local_factor (hq : q ∈ P.outer) :
    localField C.p (fixed r) =ᶠ[𝓝 (coord (d:=d) C.p q)] fixed C.H := by
  have hh := (P.smooth _ hq.2).profile.eq
  exact (continuousAt_snd.eventually hh).mono fun _ h ↦ h.symm

omit [IsManifold (Iₑ d) ∞ X] in
theorem Exposure.raw (e : P.Exposure a₀ σ) (hq : q ∈ P.outer) :
    localField C.p (fixed r * P.column w₀ i a₀ σ) =ᶠ[𝓝 (coord C.p q)]
      nearBall a₀.z σ * C.raw (P.ray w₀ i a₀) := by
  have hm := (e.sound (i:=i) (w₀:=w₀) hq.2).raw _ rfl
  have he := (local_factor hq).mul (local_column (i:=i) (w₀:=w₀) (a₀:=a₀) (σ:=σ) hq)
  filter_upwards [he,hm] with z hz hh
  exact hz.trans (by simp only [Pi.mul_apply] at *; rw [←hh]; ring)

theorem Exposure.restore (e : P.Exposure a₀ σ) (hq : q ∈ P.outer)
    (he : dist (coord C.p q) a₀.z < σ⁻¹/2) :
    fixed r * P.column w₀ i a₀ σ =ᶠ[𝓝 q] C.raw (P.ray w₀ i a₀) ∘ coord C.p := by
  have hh := (e.raw (i:=i) (w₀:=w₀) hq).trans ((e.fits.inner he).mul
    (EventuallyEq.refl _ (C.raw (P.ray w₀ i a₀))))
  rw [one_mul] at hh
  filter_upwards [patch hq.1,(coord_regular (z:=q) hq.1).continuousAt.eventually hh] with y hy hz
  change (fixed r * P.column w₀ i a₀ σ) (decode C.p (coord (d:=d) C.p y)) = _ at hz
  rwa [decode_coord hy] at hz

omit [IsManifold (Iₑ d) ∞ X] in
theorem Exposure.single (e : P.Exposure a₀ σ) (hq : q ∈ P.outer)
    (he : dist (coord C.p q) a₀.z < σ⁻¹/2) (hr : -a₀.k⁻¹ ≤ r q.2)
    (hs : P.K * (|q.1-a₀.z.1|+a₀.k⁻¹) < C.H a₀.z.2) :
    localField C.p (fixed r * P.column w₀ i a₀ σ) =ᶠ[𝓝 (coord C.p q)]
      (P.ray w₀ i a₀).wave C.T := by
  rw [←P.factor_eq hq] at hr
  have hh := (e.reach (i:=i) (w₀:=w₀) hq.2).single _ rfl e.aim hr hs
  have ht := (e.raw (i:=i) (w₀:=w₀) hq).trans ((e.fits.inner he).mul hh)
  rwa [one_mul] at ht

end Panel
end Scene

end Rays

end RobustWave
