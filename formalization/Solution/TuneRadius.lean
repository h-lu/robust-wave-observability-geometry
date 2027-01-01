module

public import Solution.TuneWindow

/-! A fixed input bound and a uniform allowance for scalar errors on a smaller open patch. -/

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
open Select Measurement
variable (C : Pencil (d+1)) (i : ColumnIndex (d+1))


def Settled (s H δ N l : ℝ) (y : V) :=
  ∃ x, ∀ a, |a| ≤ δ → A.Clear C x s H (l,y,N*l,a)

variable {A C} {s : ℝ}
theorem Point.settled [T2Space X] (hx : A.Point x) (hC : C.N = 0) (hs : 0 < s) :
    ∃ H δ : ℝ, 0 < H ∧ 0 < δ ∧ ∃ V₀ ∈ 𝓝 x,
      ∀ y ∈ V₀, ∀ N l : ℝ, |l| ≤ δ → |N*l| ≤ δ → A.Settled C s H δ N l y := by
  obtain ⟨H,hH,hc⟩ := hx.clear hC hs
  obtain ⟨e,he,he'⟩ := Metric.eventually_nhds_iff.mp hc
  refine ⟨H,e/2,hH,half_pos he,Metric.ball x e,Metric.ball_mem_nhds _ he,
    fun y hy N l hl hn ↦ ⟨x,fun a ha ↦ he' ?_⟩⟩
  simp only [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
  exact ⟨hl.trans_lt (half_lt_self he),Metric.mem_ball.mp hy,hn.trans_lt (half_lt_self he),
    ha.trans_lt (half_lt_self he)⟩

end Recovery.Compass

end RobustWave
