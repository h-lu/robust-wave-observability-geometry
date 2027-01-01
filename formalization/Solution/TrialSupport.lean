module

public import Solution.TrialPrice
public import Solution.ObservationZero

/-! A field supported spatially inside a missed interior set has zero volume measurements even on the closed time faces and zero full normal trace. -/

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

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {hB : Admissible B} {b s t M : ℝ} {w q : ℝ × X → Vec n}
    {A : Potential X n} {v : ℝ → (X → Vec n) → ℝ}
    {U P F : ℝ → Lp (Vec n) 2 B.vol} {Z Y : ℝ → H₀ hB n}
local notation "L" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
local notation "H" => H₀ hB n
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)
open Core

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)

local notation "μ" => slab B.vol b
local notation "ν" => slab B.area b
open Traj
variable {Y' : ℝ → H₀ hB n} {P' F' R : ℝ → Lp (Vec n) 2 B.vol}
    {g : ℝ × X → ℝ} {k : ℝ × X → Vec n} {W₀ G₀ : Set (ℝ × X)}

namespace Traj
theorem off_of_support (f : Traj hB n) {O : Set X}
    (hs : tsupport f.field ⊆ univ ×ˢ O) (ho : O ⊆ interior B.D)
    (hw : RelOpen (J b ×ˢ B.D) W₀) (hd : Disjoint W₀ (J b ×ˢ O)) :
    f.OffWindow b W₀ := by
  have hm := hw.measurable (measurableSet_Icc.prod hB.2.1.measurableSet)
  have h (z) (hz : z ∈ W₀) : z ∉ tsupport f.field :=
    fun h' ↦ disjoint_left.mp hd hz ⟨(hw.subset hz).1,(hs h').2⟩
  refine ⟨l2_zero_of_eqOn hm (fun z hz ↦ image_eq_zero_of_notMem_tsupport (h z hz)),
    l2_zero_of_eqOn hm ?_,l2_zero_of_eqOn hm ?_,?_⟩
  · intro z hz
    have he : (fun t ↦ f.field (t,z.2)) =ᶠ[𝓝 z.1] (0 : ℝ → Vec n) :=
      (notMem_tsupport_iff_eventuallyEq.mp (h z hz)).comp_tendsto
        (g := fun t ↦ (t,z.2)) (continuousAt_id.prodMk continuousAt_const).tendsto
    exact he.deriv_eq.trans (by simp)
  · intro z hz
    exact (hB.zero_space_deriv f.reg (isClosed_tsupport _).isOpen_compl
      (fun _ h ↦ image_eq_zero_of_notMem_tsupport h.1) (h z hz) (hw.subset hz)).1
  have : IsFiniteMeasure B.area := hB.2.2.2.2.2.2.2.1
  apply Lp.ext
  refine (hB.traceD_memLp f.reg b).coeFn_toLp.trans (EventuallyEq.trans ?_
    (Lp.coeFn_zero _ _ _).symm)
  filter_upwards [slab_support b isClosed_frontier.measurableSet hB.area_ae] with z hz
  exact Lorentz.trace_zero B (notMem_tsupport_iff_eventuallyEq.mp
    (fun h' ↦ hz.2.2 (ho (hs h').2)))
end Traj

end RobustWave
