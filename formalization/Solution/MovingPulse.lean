module

public import Solution.WaveFront
public import Solution.CoreFamily
public import Solution.WallFactor

/-! Nested smooth cutoffs for the positive real wave. The exponent stays constant on the whole transition of the innermost cutoff. -/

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

open Real Lorentz.Repair
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {b l a μ k σ : ℝ} {j : ℕ} {q : ℝ × X} {g : ℝ × X → ℝ}
  {E : Set (ℝ × X)} {o : X} {stat : Prop} {G : Front B b E o stat}
variable {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d X W}
  {D L M N : ι → ℝ} {c : Bool} {e : ℤ}


structure Pulse (G : Front B b E o stat) where
  a : ℝ
  pos : 0 < a
  small : 2*a < G.pad
  χ : ℝ × X → ℝ
  φ : ℝ × X → ℝ
  smooth : Reg d χ
  regular : Reg d φ
  nonneg : ∀ q, 0 ≤ χ q
  off : ∀ q, G.inside q ≤ a → χ =ᶠ[𝓝 q] 0
  on : ∀ q, 2*a ≤ G.inside q → χ =ᶠ[𝓝 q] 1
  low : ∀ q, G.inside q ≤ 2*a → φ =ᶠ[𝓝 q] fun _ ↦ -((1+a⁻¹)^2+1)
  high : ∀ q, G.pad ≤ G.inside q → φ =ᶠ[𝓝 q] 0

variable [IsManifold (Iₑ d) ∞ X] [T2Space X]

theorem Front.pulse [SecondCountableTopology X] (G : Front B b E o stat) :
    Nonempty (Pulse G) := by
  let := ChartedSpace.locallyCompactSpace (Vec d) X
  let a := G.pad/4
  have ha : 0 < a := by unfold a; linarith [G.pos]
  have hb : 2*a < G.pad := by unfold a; linarith [G.pos]
  obtain ⟨χ,h₀,h₁,hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (Iₛ d)
    (isClosed_le G.cin (continuous_const (y:=a)))
    (isClosed_le (continuous_const (y:=2*a)) G.cin)
    (Set.disjoint_left.mpr fun q (hx : G.inside q ≤ a) (hy : 2*a ≤ G.inside q) ↦ by linarith)
      (n:=⊤)
  obtain ⟨ψ,hl,hh,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (Iₛ d)
    (isClosed_le (continuous_const (y:=G.pad)) G.cin)
    (isClosed_le G.cin (continuous_const (y:=2*a)))
    (Set.disjoint_left.mpr fun q (hx : G.pad ≤ G.inside q) (hy : G.inside q ≤ 2*a) ↦
      hb.not_ge (hx.trans hy)) (n:=⊤)
  let M := -((1+a⁻¹)^2+1)
  refine ⟨a,ha,hb,χ,fun q ↦ M*ψ q,χ.contMDiff,contMDiff_const.mul ψ.contMDiff,
    fun q ↦ (hχ q).1,fun _ h ↦ h₀.filter_mono (nhds_le_nhdsSet h),
    fun _ h ↦ h₁.filter_mono (nhds_le_nhdsSet h),?_,?_⟩
  · intro q hq
    filter_upwards [hh.filter_mono (nhds_le_nhdsSet hq)] with z hz
    simp [hz,M]
  intro q hq
  filter_upwards [hl.filter_mono (nhds_le_nhdsSet hq)] with z hz
  simp [hz]

end Rays

end RobustWave
