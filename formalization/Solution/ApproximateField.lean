module

public import Solution.ResidualLaws

/-! Uniform weighted trial fields on a manifold. The weight class of the quotient can vary. The defect always has to decay rapidly. -/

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


structure ApproxField (B : Body d X) (r : ℝ × X → ℝ)
    (T : Track d X W) (c : Bool) (V₀ F : Family ι X) : Prop where
  field : Jets T 1 c F
  defect : Jets T 1 true (fun i ↦ Repair.defect B (r * F i) (V₀ i))

namespace ApproxField

omit [T2Space X] [IsManifold (Iₑ d) ∞ X] in
theorem forget (h : ApproxField B r T c₁ V₀ F) : ApproxField B r T false V₀ F :=
  ⟨h.field.forget,h.defect⟩

omit [T2Space X] in
theorem congr (h : ApproxField B r T c₁ V₀ F) (he : T.agrees F H) :
    ApproxField B r T c₁ V₀ H :=
  ⟨h.field.congr he,h.defect.congr (he.mono fun _ hi ↦ defect_germ B _
    ((EventuallyEq.refl _ r).mul hi))⟩

theorem off (h : T.agrees F 0) : ApproxField B r T c₁ V₀ F := by
  refine ⟨(Jets.zero T 1 c₁).congr (h.mono fun _ hi ↦ hi.symm),(Jets.zero T 1 true).congr ?_⟩
  filter_upwards [h] with i hi
  have he := defect_germ B (V₀ i) ((EventuallyEq.refl _ r).mul hi)
  change Repair.defect B (r*F i) (V₀ i) =ᶠ[𝓝 (T.atPt i)] Repair.defect B (r*0) (V₀ i) at he
  rw [mul_zero,defect_zero] at he
  exact he.symm

theorem negligible (hB : Admissible B) (hr : Loc d r T.limit)
    (hv : Jets T 0 false V₀) (hf : Jets T 1 true F) : ApproxField B r T c₁ V₀ F := by
  have hh := (Jets.fixed T hr).mul hf
  rw [zero_add,Bool.false_or] at hh
  refine ⟨?_,hh.residual hv hB⟩
  cases c₁
  · exact hf.forget
  exact hf

theorem add (h : ApproxField B r T c₁ V₀ F) (h' : ApproxField B r T c₁ V₀ H)
    (hr : Loc d r T.limit) : ApproxField B r T c₁ V₀ (F+H) := by
  have hm := (Jets.fixed T hr).mul h.field
  have hn := (Jets.fixed T hr).mul h'.field
  refine ⟨h.field.add h'.field,(h.defect.add h'.defect).congr ?_⟩
  filter_upwards [hm.reg,hn.reg] with i hu hv
  filter_upwards [hu.eventually_nhds,hv.eventually_nhds] with z hz hz'
  change _ = Repair.defect B (r*(F i+H i)) (V₀ i) z
  rw [mul_add]
  exact (Local.add_defect hz hz' B (V₀ i)).symm

theorem scale (h : ApproxField B r T c₁ V₀ F) (hr : Loc d r T.limit)
    {a : ι → ℝ} (ha : Poly R a) :
    ApproxField B r T c₁ V₀ (fun i ↦ a i • F i) := by
  have h₁ := Jets.parameter T (Grade.plain ha W)
  have hm := (Jets.fixed T hr).mul h.field
  refine ⟨by simpa only [zero_add,Bool.false_or] using! h₁.mul h.field,(h₁.mul h.defect).congr ?_⟩
  filter_upwards [hm.reg] with i hu
  filter_upwards [hu.eventually_nhds] with z hz
  rw [mul_smul_comm]
  exact (Local.scale_defect hz B (V₀ i) (a i)).symm
end ApproxField

end Lorentz.Repair

end RobustWave
