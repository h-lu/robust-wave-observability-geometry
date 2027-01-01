module

public import Solution.CarlemanBulk

/-! Control of the boundary flux on each patch. A nonpositive outward derivative allows the choice R = 0. The time faces never contribute. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w v : ℝ × X → Vec n} {A : Potential X n}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
namespace Lorentz
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

local notation "μ" => slab B.vol b
local notation "ν" => slab B.area b

variable {O : Set (ℝ × X)} {c K R : ℝ}

theorem current_eq (hB : Admissible B) (hb : -b ≤ b)
    (hg : Reg d g) (hφ : Reg d φ) (hz : ∀ t, ∀ x ∈ frontier B.D, g (t,x) = 0)
    (ht : ∀ z ∈ tsupport g, z.1 ∈ Ioo (-b) b) (s β : ℝ) :
    (∫ z, current B s β φ (conj s φ g) z ∂μ) =
      ∫ z, -2*s * traceD B φ z * traceD B (conj s φ g) z^2 ∂ν := by
  have he (t : ℝ) (he : t = -b ∨ t = b) (x : X) : conj s φ g =ᶠ[𝓝 (t,x)] 0 := by
    refine conj_zero (notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ ?_)) φ s
    have hh : t ∈ Ioo (-b) b := ht _ h
    exact he.elim (ne_of_gt hh.1) (ne_of_lt hh.2)
  exact current_wall hB hb (conj_reg hφ hg s) hφ (fun t x hx ↦ by simp [hz _ x hx])
    (fun t ht' x ↦ (he t ht' x).eq_of_nhds)
    (fun r t ht' x ↦ G_zero B (he t ht' x) r) s β

theorem weighted_trace_int (hB : Admissible B) (b s : ℝ) (hg : Reg d g) (hφ : Reg d φ) :
    Integrable (fun z ↦ e s (φ z)^2 * traceD B g z^2) (slab B.area b) := by
  have : IsFiniteMeasure B.area := hB.2.2.2.2.2.2.2.1
  exact slab_integrable hB.wall_compact hB.area_ae
    ((((e_reg s).continuous.comp hφ.continuous).continuousOn.pow 2).mul
      ((hB.traceD_continuous hg b).pow 2))

theorem current_bound (hB : Admissible B) (hb : -b ≤ b)
    (hg : Reg d g) (hφ : Reg d φ) (hz : ∀ t, ∀ x ∈ frontier B.D, g (t,x) = 0)
    (ht : ∀ z ∈ tsupport g, z.1 ∈ Ioo (-b) b)
    (hw : ∀ z ∈ tsupport g, z.2 ∈ frontier B.D → traceD B φ z ≤ R)
    (hs : 0 ≤ s) (β : ℝ) :
    (-2*s*R)*(∫ z, e s (φ z)^2 * traceD B g z^2 ∂ν) ≤
      ∫ z, current B s β φ (conj s φ g) z ∂μ := by
  have : IsFiniteMeasure B.area := hB.2.2.2.2.2.2.2.1
  rw [current_eq hB hb hg hφ hz ht,← integral_const_mul]
  have hi := hB.traceD_continuous (conj_reg hφ hg s) b
  refine integral_mono_ae ((weighted_trace_int hB b s hg hφ).const_mul _)
    (slab_integrable hB.wall_compact hB.area_ae
      ((continuousOn_const.mul (hB.traceD_continuous hφ b)).mul (hi.pow 2))) ?_
  filter_upwards [slab_support b isClosed_frontier.measurableSet hB.area_ae] with z h
  rw [trace_conj B hφ hg s (hz _ _ h.2)]
  by_cases ha : z ∈ tsupport g
  · linarith only [mul_le_mul_of_nonneg_right (hw z ha h.2)
      (show 0 ≤ 2*s*e s (φ z)^2 * traceD B g z^2 by positivity)]
  simp [trace_zero B (notMem_tsupport_iff_eventuallyEq.mp ha)]

end Lorentz

end RobustWave
