module

public import Solution.BeamRates

/-! The local cometric and first-order drift of the spacetime wave equation, extended off the chart. -/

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

namespace Waves
open Layer Lorentz.Repair
variable {z : Site d} {a b : ℝ × X → ℝ} {f g : Site d → ℝ} {P : Operator d} {T : Tube d}
    {r : ℝ × X} {ξ : Vec d}


theorem extend_germ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E} {f : E → F}
    (hf : ∀ᶠ y in 𝓝 x, SmAt f y) : ∃ g, Sm g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨g,hg,_,he⟩ := smooth_extension (f:=f) (isCompact_singleton (x:=x))
    (by simpa using hf)
  exact ⟨g,hg,he x rfl⟩

def principal (B : Body d X) (p : X) : Slot d → Slot d → Vec d → ℝ
  | none,none,_ => -1
  | some i,some j,y => (metric B p y)⁻¹ i j
  | _,_,_ => 0

def drift (B : Body d X) (p : X) : Slot d → Vec d → ℝ
  | none,_ => 0
  | some k,y => -(∑ i, ∑ j, (metric B p y)⁻¹ i j * gamma B p y (axis i) (axis j) k)

structure Matches (P : Operator d) (B : Body d X) (p : X) (z : Site d) : Prop where
  coeff : ∀ i j, P.coeff i j z = principal B p i j z.2
  lower : ∀ i, P.drift i z = drift B p i z.2

theorem principal_symm (B : Body d X) (p : X) (i j : Slot d) (x : Vec d) :
    principal B p i j x = principal B p j i x := by
  cases i <;> cases j <;> first | rfl | exact metric_inv_symm B p x _ _

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem principal_smooth (hx : x ∈ (chartAt (Vec d) p).target) (i j : Slot d) :
    SmAt (principal B p i j) x := by
  cases i <;> cases j <;> first | exact contDiffAt_const | exact hB.inverse_smooth hx _ _

theorem drift_smooth (hx : x ∈ (chartAt (Vec d) p).target) (i : Slot d) :
    SmAt (drift B p i) x := by
  cases i with
  | none => exact contDiffAt_const
  | some k =>
    exact (ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ (hB.inverse_smooth hx i j).mul
      ((EuclideanSpace.proj k).contDiff.contDiffAt.comp x (hB.gamma_reg hx _ _))).neg

theorem operator_exists (hx : x ∈ (chartAt (Vec d) p).target) :
    ∃ P : Operator d, ∀ᶠ y in 𝓝 x, ∀ t : ℝ, Matches P B p (t,y) := by
  have h := (chartAt (Vec d) p).open_target.eventually_mem hx
  choose α ha he using (fun i j ↦ extend_germ (f:=principal B p i j)
    (h.mono fun _ hy ↦ principal_smooth hB hy i j))
  choose β hb hf using (fun i ↦ extend_germ (f:=drift B p i)
    (h.mono fun _ hy ↦ drift_smooth hB hy i))
  let P : Operator d := {
    coeff := fun i j z ↦ (α i j z.2 + α j i z.2)/2
    drift := fun i z ↦ β i z.2
    reg := fun i j ↦ (((ha i j).add (ha j i)).comp contDiff_snd).div_const _
    smooth := fun i ↦ (hb i).comp contDiff_snd
    symm := fun i j ↦ funext fun z ↦ by rw [add_comm] }
  refine ⟨P,?_⟩
  have hh : ∀ᶠ y in 𝓝 x, ∀ i j, α i j y = principal B p i j y :=
    eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ he i j
  have hg : ∀ᶠ y in 𝓝 x, ∀ i, β i y = drift B p i y := eventually_all.2 fun i ↦ hf i
  filter_upwards [hh,hg] with y hy hv t
  refine ⟨fun i j ↦ ?_,hv⟩
  change (α i j y + α j i y)/2 = principal B p i j y
  rw [hy,hy,principal_symm B p i j]
  ring

end Waves

end Rays

end RobustWave
