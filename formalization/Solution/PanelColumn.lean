module

public import Solution.PanelCut

/-! Single divided column and localization of its possible nonzero germs. -/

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


structure Exposure (a : Guide.Setup d) (σ : ℝ) : Prop where
  fits : P.Fits a.z σ
  inner : 0 ≤ C.H a.z.2
  high : P.N ≤ a.k
  mass : P.N*|a.m| ≤ a.k

def ray (w : Bool) (i : ColumnIndex d) (a : Guide.Setup d) := P.G.shot w i a
def column (w : Bool) (i : ColumnIndex d) (a : Guide.Setup d) (σ : ℝ) :=
  post (C:=C) a.z σ (C.divided (P.ray w i a))

variable {P} (e : P.Exposure a₀ σ)


theorem Exposure.member (e : P.Exposure a₀ σ) : a₀.z ∈ closedBall C.o P.rad :=
  e.fits.mem (by rw [dist_self]; exact (inv_pos.mpr e.fits.pos).le)

theorem Exposure.good (e : P.Exposure a₀ σ) : P.G.Qualified P.δ a₀ :=
  P.ordered _ e.member _ _ e.high e.mass

theorem Exposure.aim (e : P.Exposure a₀ σ) :
    C.Aimed (P.ray w₀ i a₀) a₀.z := e.good.aimed _ _ e.inner

theorem Exposure.sound (e : P.Exposure a₀ σ) (hz : z ∈ closedBall C.o P.rad) :
    C.AtLabel (P.ray w₀ i a₀).ξ z := P.coverage _ (e.good.near _ _) z hz

theorem Exposure.reach (e : P.Exposure a₀ σ) (hz : z ∈ closedBall C.o P.rad) :
    C.Bound (P.ray w₀ i a₀).ξ a₀.z z P.c P.K :=
  P.reach _ (e.good.near _ _) _ e.member _ hz

theorem Exposure.check (e : P.Exposure a₀ σ) (hz : z ∈ closedBall C.o P.rad)
    (he : dist z a₀.z ≤ (a₀.k^P.n)⁻¹) : P.G.Consistent a₀ z :=
  P.mesh _ e.good e.high e.member _ hz he


variable [IsManifold (Iₑ d) ∞ X] [T2Space X]

theorem Exposure.reg (e : P.Exposure a₀ σ) : Reg d (P.column w₀ i a₀ σ) :=
  e.fits.reg (C.divided_reg _)

theorem Exposure.live (e : P.Exposure a₀ σ)
    (h : ¬ P.column w₀ i a₀ σ =ᶠ[𝓝 q] 0) :
    q ∈ P.outer ∧ dist (coord C.p q) a₀.z ≤ σ⁻¹ ∧
    ¬ C.divided (P.ray w₀ i a₀) =ᶠ[𝓝 (coord C.p q)] 0 := by
  have hq : q ∈ P.outer := by by_contra hn; exact h (e.fits.off hn)
  have hp := post_patch (C:=C) (g:=C.divided (P.ray w₀ i a₀)) (a:=a₀.z) (σ:=σ) hq.1
  have hc := (coord_regular (z:=q) hq.1).continuousAt.tendsto
  refine ⟨hq,?_,?_⟩
  · by_contra! hn
    apply h
    filter_upwards [hp,hc.eventually ((continuous_id.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds hn))] with y hy he
    rw [id_eq] at he
    exact hy.trans (by simp [e.fits.cut he])
  intro hn
  apply h
  filter_upwards [hp,hc.eventually hn] with y hy he
  exact hy.trans (by simp [he])

theorem Exposure.control (e : P.Exposure a₀ σ)
    (h : ¬ P.column w₀ i a₀ σ =ᶠ[𝓝 q] 0) (hr : -a₀.k⁻¹ ≤ r q.2) :
    let ξ := (P.ray w₀ i a₀).ξ
    C.Control (ξ,a₀.z) (ξ,coord C.p q) a₀.k⁻¹ P.c P.K := by
  obtain ⟨hq,_,he⟩ := e.live h
  rw [←P.factor_eq hq] at hr
  exact (e.reach (i:=i) (w₀:=w₀) hq.2).decay _ rfl e.aim hr he

end Panel
end Scene

end Rays

end RobustWave
