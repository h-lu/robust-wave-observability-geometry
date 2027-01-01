module

public import Solution.NativeColumns

/-! Usable chart regions with a fixed transverse frame and a quantitative wall retraction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass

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
variable (A : Compass B r)
local notation "cₐ" => chartAt (Vec (d+1)) A.p


def normal (y : V) := A.U.F y A.U.axis.normal

structure Point (y : V) : Prop where
  profile : ProfileAt r A.p y A.R
  acts : MatchesAt B A.p A.P y
  aligned : Ortho.Iso B A.p y (A.U.F y)
  axis : A.normal y = unitOut B A.p A.ρ y
  wall : A.R y = 0 → Tangent A.R y (cross A.U) ∧ δ (A.normal y) A.R y = -1
  retract : |A.R y| ≤ A.M⁻¹ →
    A.R (A.up (A.down y)) = 0 ∧ dist (A.up (A.down y)) y ≤ A.M * |A.R y|

def ready (x : V) := ∀ᶠ y in 𝓝 x, A.Point y
def zone := {q : X | q ∈ (cₐ).source ∧ A.ready ((cₐ) q)}

omit [IsManifold Iₘ ∞ X]

theorem open_zone : IsOpen A.zone := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  filter_upwards [(cₐ).open_source.mem_nhds hq.1,
    ((cₐ).continuousAt hq.1).eventually hq.2.eventually_nhds] with z hz hy
  exact ⟨hz,hy⟩

theorem center : A.p ∈ A.zone := by
  refine ⟨mem_chart_source ..,?_⟩
  filter_upwards [A.start] with y hy
  exact ⟨hy.1,hy.2.1,hy.2.2.1.1,hy.2.2.1.2,hy.2.2.2.1,hy.2.2.2.2⟩

variable {A}
theorem ready.atPoint (h : A.ready y) : A.Point y := h.self_of_nhds
theorem ready.near (h : A.ready y) : ∀ᶠ w in 𝓝 y, A.ready w := h.eventually_nhds

theorem Point.source (h : A.Point y) : (cₐ).symm y ∈ (cₐ).source :=
  (cₐ).map_target h.profile.target

theorem Point.level (h : A.Point y) (hz : A.R y = 0) : A.up (A.down y) = y := by
  have hh := (h.retract (by rw [hz,abs_zero];exact (inv_pos.mpr A.pos).le)).2
  simpa [hz,dist_le_zero] using hh

theorem on_chart (hq : q ∈ A.zone) : A.Point ((cₐ) q) := ready.atPoint hq.2
theorem value (hq : q ∈ A.zone) : A.R ((cₐ) q) = r q := by
  rw [(on_chart hq).profile.eval,(cₐ).left_inv hq.1]

theorem to_zone (hx : A.ready x) : (cₐ).symm x ∈ A.zone :=
  ⟨hx.atPoint.source,by rwa [(cₐ).right_inv hx.atPoint.profile.target]⟩

end Recovery.Compass

end RobustWave
