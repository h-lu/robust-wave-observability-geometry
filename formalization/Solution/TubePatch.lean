module

public import Solution.CoreFamily

/-! Patch where a real beam solves the original scalar equation up to its explicit high-order source. -/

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


structure Represents (B : Body d X) (p : X) (A : MassLaw d X) (T : Tube d)
    (ξ : Vec d) (z : Site d) : Prop where
  target : z.2 ∈ (chartAt (Vec d) p).target
  correct : Matches T.op B p z
  scaled : ∀ D : Beam d, T.pot (D.knobs,z) = D.knobs.1^2 * localField p (A.atMass D.mass) z
  transport : ∃ u, T.Good ξ z u

variable {A : MassLaw d X} {D : Beam d}
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]

theorem Represents.defect (h : Represents B p A T D.ξ (coord p r)) (hB : Admissible B)
    (hD : D.Valid) (hr : r.2 ∈ (chartAt (Vec d) p).source)
    (ha : Local (d:=d) a r) (he : localField p a =ᶠ[𝓝 (coord (d:=d) p r)] D.wave T) :
    defect B a (A.atMass D.mass) r = D.source T (coord p r) := by
  obtain ⟨u,hg⟩ := h.transport
  have hh := hD.defect hg (h.scaled D)
  have hv (b : ℝ × X → ℝ) : localField p b (coord (d:=d) p r) = b r :=
    congrArg b (decode_coord hr)
  rw [Operator.defect,hv,←he.eq_of_nhds,hv] at hh
  rw [Lorentz.Repair.defect,Pi.sub_apply,Pi.mul_apply,h.correct.wave hB ha hr,T.op.congr he]
  exact hh

omit [MeasurableSpace X] [T2Space X] in
theorem source_pull (hr : r.2 ∈ (chartAt (Vec d) p).source) (hf : Sm f) :
    Local (d:=d) (f ∘ coord p) r := by
  filter_upwards [patch hr] with x hx
  exact coord_regular_comp hx hf.contDiffAt

omit [MeasurableSpace X] [T2Space X] [IsManifold (Iₑ d) ∞ X] in
theorem field_pull (hr : r.2 ∈ (chartAt (Vec d) p).source) (f : Site d → ℝ) :
    localField p (f ∘ coord p) =ᶠ[𝓝 (coord p r)] f := by
  filter_upwards [target_near (z:=coord p r) ((chartAt _ _).map_source hr)] with z hz
  exact congrArg f (coord_decode hz)

theorem Represents.beam (h : Represents B p A T D.ξ (coord p r)) (hB : Admissible B)
    (hD : D.Valid) (hr : r.2 ∈ (chartAt (Vec d) p).source) :
    Lorentz.Repair.defect B (D.wave T ∘ coord p) (A.atMass D.mass) r = D.source T (coord p r) :=
  h.defect hB hD hr (source_pull hr (D.wave_reg _)) (field_pull hr _)

end Waves

end Rays

end RobustWave
