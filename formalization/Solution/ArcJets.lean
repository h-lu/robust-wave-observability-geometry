module

public import Solution.TrialProjection

/-! Jets of the quadratic input arc with an arbitrary scalar time parameter. -/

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


def speedAt (B : Body d X) (p : X) (z : Site d) (v : Vec d) (t : ℝ) :=
  nullV v - t • kick B p z.2 v

theorem arc_alt (B : Body d X) (p : X) (z : Site d) (v : Vec d) :
    arc B p z v = fun t ↦ z + t • nullV v - (1/2*t^2 : ℝ) • kick B p z.2 v := by
  ext1 t
  simp only [arc,chordV,smul_sub,smul_smul,←add_sub_assoc]
  rw [show t*(t/2)=1/2*t^2 by ring]

theorem arc_reg (B : Body d X) (p : X) (z : Site d) (v : Vec d) :
    Sm (arc B p z v) := by
  rw [arc_alt]
  fun_prop

theorem arc_rate (B : Body d X) (p : X) (z : Site d) (v : Vec d) (t : ℝ) :
    HasDerivAt (arc B p z v) (speedAt B p z v t) t := by
  rw [arc_alt]
  have ht := hasDerivAt_id' t
  have hh := ((hasDerivAt_const t z).add (ht.smul_const (nullV v))).sub
    ((((ht.pow 2).const_mul (1/2))).smul_const (kick B p z.2 v))
  simpa [speedAt,show (1/2:ℝ)*2=1 by norm_num,←mul_assoc] using! hh

theorem arc_first (B : Body d X) (p : X) (z : Site d) (v : Vec d)
    (hs : DifferentiableAt ℝ σ z₀) (w₀ : E₀) :
    fderiv ℝ (arc B p z v ∘ σ) z₀ w₀ = fderiv ℝ σ z₀ w₀ • speedAt B p z v (σ z₀) :=
  DFunLike.congr_fun ((arc_rate B p z v (σ z₀)).hasFDerivAt.comp z₀ hs.hasFDerivAt).fderiv w₀

theorem arc_second (B : Body d X) (p : X) (z : Site d) (v : Vec d)
    (hs : Along σ z₀ w₀ c 0) :
    fderiv ℝ (fun y ↦ fderiv ℝ (arc B p z v ∘ σ) y w₀) z₀ w₀ =
      -(c^2 • kick B p z.2 v) := by
  have he : (fun y ↦ fderiv ℝ (arc B p z v ∘ σ) y w₀) =ᶠ[𝓝 z₀]
      fun y ↦ fderiv ℝ σ y w₀ • speedAt B p z v (σ y) := by
    filter_upwards [hs.reg.eventually (by simp)] with y hy
    exact arc_first _ _ _ _ (hy.differentiableAt (by norm_num)) _
  have hh := (c2_direction hs.reg w₀).fun_smul ((hasFDerivAt_const (nullV v) z₀).fun_sub
    ((hs.reg.differentiableAt (by norm_num)).hasFDerivAt.smul_const (kick B p z.2 v)))
  rw [he.fderiv_eq]
  unfold speedAt
  rw [hh.fderiv]
  have hz := (c2_second hs.reg w₀ w₀).symm.trans hs.second
  simp [ContinuousLinearMap.flip_apply,hs.first,hz,smul_smul,sq]

end Rays

end RobustWave
