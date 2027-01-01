module

public import Solution.ArcJets

/-! Pull back a comparison along the quadratic input arc and the output coordinate, including all gain terms. -/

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
variable {z : Site d} {j : Joint d} {l : Cov d} {q : Jet d}
  {a : Data d} {ρ : Vec d → ℝ} {b C : ℝ} {S F : Set (ℝ × X)}
  {U V : Set (Site d)} {H : TwoForm (Site d)} {G : TwoForm (Joint d)}

variable {r : ℝ × X} {g : X → X × ℝ} {M : ℝ → Set ((ℝ × X) × (ℝ × X) × ℝ × X)}
    {K L R T : Set (ℝ × X)}
open WallChart

variable {Φ : (ℝ × X) × (ℝ × X) → ℝ} {i : (ℝ × X) × (ℝ × X)}
    {φ : Joint d → ℝ}

open Profile
variable {τ : TimeCost} {A : Flight B p x} {e θ : ℝ} {m : X → ℝ} {L₀ : X × X → ℝ}
    {J₀ : Joint d → ℝ} {P : Grid B} {η : ℝ}

variable {I : Set ℝ} {H₀ : Tile B} {a₁ : ℝ} {r₀ : X}
variable {up : Prop} {y₀ : ℝ × X} {t₀ : ℝ}
variable {h : ℝ} {α : (ℝ × X) × Vec d} {y₁ : ℝ × X}
    {E : Set (ℝ × X)} {f : Site d → ℝ} {ξ : ℝ} {D : Set X}

variable {a₀ : Spot d X}

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {σ : E₀ → ℝ} {Y : E₀ → Site d} {z₀ w₀ : E₀}
  {Z W : Site d} {c : ℝ}


def alongArc (B : Body d X) (p : X) (z : Site d) (v : Vec d)
    (σ : E₀ → ℝ) (Y : E₀ → Site d) (y : E₀) := (arc B p z v (σ y),Y y)

def charge (B : Body d X) (p : X) (z : Site d) (v : Vec d) (φ : Joint d → ℝ) (h : ℝ)
    (σ : E₀ → ℝ) (Y : E₀ → Site d) (y : E₀) :=
  φ (alongArc B p z v σ Y y) - gain h (σ y)

theorem alongArc_df (B : Body d X) (p : X) (z : Site d) (v : Vec d)
    (hs : DifferentiableAt ℝ σ z₀) (hy : DifferentiableAt ℝ Y z₀) (w₀ : E₀) :
    fderiv ℝ (alongArc B p z v σ Y) z₀ w₀ =
      (fderiv ℝ σ z₀ w₀ • speedAt B p z v (σ z₀),fderiv ℝ Y z₀ w₀) := by
  rw [←arc_first B p z v hs]
  exact DFunLike.congr_fun ((((arc_reg B p z v).differentiable (by simp) _).comp z₀ hs).hasFDerivAt.prodMk
    hy.hasFDerivAt).fderiv _

theorem alongArc_second (B : Body d X) (p : X) (z : Site d) (v : Vec d)
    (hs : Along σ z₀ w₀ c 0) (hy : ContDiffAt ℝ 2 Y z₀)
    (hl : fderiv ℝ (fun y ↦ fderiv ℝ Y y w₀) z₀ w₀ = 0) :
    fderiv ℝ (fun y ↦ fderiv ℝ (alongArc B p z v σ Y) y w₀) z₀ w₀ =
      (-(c^2 • kick B p z.2 v),0) := by
  let f := arc B p z v ∘ σ
  have hf : ContDiffAt ℝ 2 f z₀ := ((arc_reg B p z v).of_le (by simp)).contDiffAt.comp z₀ hs.reg
  have he : (fun y ↦ fderiv ℝ (alongArc B p z v σ Y) y w₀) =ᶠ[𝓝 z₀]
      fun y ↦ (fderiv ℝ f y w₀,fderiv ℝ Y y w₀) := by
    filter_upwards [hf.eventually (by simp),hy.eventually (by simp)] with y hh hh'
    exact DFunLike.congr_fun ((hh.differentiableAt (by norm_num)).hasFDerivAt.prodMk
      (hh'.differentiableAt (by norm_num)).hasFDerivAt).fderiv w₀
  rw [he.fderiv_eq,((c2_direction hf w₀).prodMk (c2_direction hy w₀)).fderiv]
  exact Prod.ext ((c2_second hf w₀ w₀).symm.trans (arc_second _ _ _ _ hs))
    ((c2_second hy w₀ w₀).symm.trans hl)

theorem gain_along (hs : Along σ z₀ w₀ c 0) (h : ℝ) :
    Along (fun y ↦ gain h (σ y)) z₀ w₀ (-4*h*σ z₀*c) (-4*h*c^2) :=
  (((Along.const z₀ w₀ (h^2)).sub (hs.sq.const_mul 2)).const_mul h).eq (by ring) (by ring)

end Rays

end RobustWave
