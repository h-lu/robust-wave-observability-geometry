module

public import Solution.WallGauge

/-! A scale-independent criterion for the full wall correction, retaining the physical field weight. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Lorentz.Repair

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w u' v : ℝ × X → ℝ}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

variable {f h l c e k u₀ : ℝ × X → ℝ}

local notation "Loc" m:max b:max c:max => Local (d := m) b c
variable [T2Space X]

variable {ι : Type*} {R : Scale ι} {W : Weight R}
  {e₁ e₂ e₃ : ℤ} {c₁ c₂ : Bool} {m n₀ : ℕ}
variable {F H U₀ A₀ V₀ C D R₀ D₀ E₀ W₀ : Family ι X}

variable {T : Track d X W}


namespace Dirichlet

structure Input (B : Body d X) (r : ℝ × X → ℝ) (T : Track d X W)
    (W₀ H V₀ : Family ι X) : Prop where
  good : Admissible B
  wall : Loc d r T.limit
  nondeg : denom B r T.limit ≠ 0
  quotient : Jets T 1 false W₀
  weight : Jets T 1 false H
  evaluates : T.get H =ᶠ[R.l] W.val
  background : Jets T 0 false V₀
  residual : Jets T 1 true (fun i ↦ defect B (r * W₀ i) (V₀ i))
  nonsingular : UnitAt W 0 (T.get fun i ↦ size B (W₀ i) (H i))

namespace Input

variable (hD : Input B r T W₀ H V₀)
include hD

theorem stage :
    Jets T 1 true ((fun i ↦ (prepared B r (W₀ i) (V₀ i)).1) - W₀) ∧
    Jets T 1 true (fun i ↦ (prepared B r (W₀ i) (V₀ i)).2) :=
  descent_rates hD.good (Jets.fixed T hD.wall) (Jets.fixed T
    (local_psi hD.good hD.wall hD.nondeg)) hD.background hD.residual 10

theorem lower :
    UnitAt W 0 (T.get fun i ↦ size B (prepared B r (W₀ i) (V₀ i)).1 (H i)) :=
  stable_four hD.quotient hD.stage.1 hD.weight (T.weigh hD.evaluates) hD.good hD.nonsingular

theorem rates :
    Parts.Rates B T (fun i ↦ trial B r (W₀ i) (V₀ i)) V₀
      (fun i ↦ parts B r (W₀ i) (H i) (V₀ i)) :=
  Parts.rates_factors hD.good (Jets.fixed T hD.wall) (hD.stage.1.restore hD.quotient)
    hD.weight hD.evaluates hD.lower hD.background hD.stage.2

theorem ready :
    ∀ᶠ i in R.l, Ready B r (W₀ i) (H i) (V₀ i) (T.atPt i) := by
  have hd : Loc d (denom B r) T.limit := (hD.wall.quad hD.good).add (hD.wall.pow 2)
  filter_upwards [(Jets.fixed T hD.wall).reg,hD.quotient.reg,hD.weight.reg,
    (T.weigh hD.evaluates).1,hD.background.reg,hD.lower.1,hD.rates.invert.1,
    T.tend.eventually (hd.reg.continuousAt.eventually_ne hD.nondeg)]
    with i hr hw hh hp hv hl hi hn
  exact ⟨hr,hn,hw,hh,hp,hv,hl,hi⟩

theorem wave :
    Jets T 1 false (fun i ↦ solve B r (W₀ i) (H i) (V₀ i)) :=
  hD.rates.move.restore hD.rates.field

theorem potential :
    Jets T 0 true (fun i ↦ shift B r (W₀ i) (H i) (V₀ i)) := hD.rates.shift

end Input
end Dirichlet

end Lorentz.Repair

end RobustWave
