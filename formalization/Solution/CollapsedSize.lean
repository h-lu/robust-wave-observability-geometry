module

public import Solution.ReadingSurvival
public import Solution.WallRates

/-! If the four-generator size has no polynomial reciprocal, each normalized generator is rapidly decreasing. -/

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


structure Collapsed (B : Body d X) (T : Track d X W) (F : Family ι X) : Prop where
  value : Grade W 1 true (T.get F)
  square : Grade W 2 true (T.get fun i ↦ Q B (F i))
  mixed : Grade W 3 true (T.get fun i ↦ S B (F i))
  last : Grade W 4 true (T.get fun i ↦ Z B (F i))

omit [T2Space X] [IsManifold (Iₑ d) ∞ X]

theorem collapsed (ht : Packet.Thin R) (hw : T.get H =ᶠ[R.l] W.val)
    (hu : ¬ UnitAt W 0 (T.get fun i ↦ size B (F i) (H i))) : Collapsed B T F := by
  have hh := (Packet.dichotomy ht W _).resolve_left hu
  constructor
  all_goals
    apply Grade.quick
    apply Packet.small_square hh
    filter_upwards [hw] with i hi
    change H i (T.atPt i) = W.val i at hi
    simp [normalized,Track.get,size,hi]
    linarith only [sq_nonneg (F i (T.atPt i) / W.val i),
      sq_nonneg (Q B (F i) (T.atPt i) / W.val i^2),
      sq_nonneg (S B (F i) (T.atPt i) / W.val i^3),
      sq_nonneg (Z B (F i) (T.atPt i) / W.val i^4)]

end Lorentz.Repair

end RobustWave
