module

public import Solution.CollapsedSize

/-! A degenerate four-generator system remains degenerate after multiplication by any fixed smooth scalar. -/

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


theorem Collapsed.multiply (h : Collapsed B T F) (hB : Admissible B) (hr : Loc d r T.limit)
    (hw : Jets T 1 false F) : Collapsed B T (fun i ↦ r*F i) := by
  have ht := Jets.fixed T hr
  have hq := hw.quad hB
  have ha : Jets T 1 false (fun i ↦ q₁ B r (F i)) :=
    ((ht.mul (ht.form hw hB)).smul 2).add (hw.mul (ht.quad hB))
  have hqg := (ht.mul hw).quad hB
  have hl := ha.add ((ht.mul (ht.form hw hB)).smul 2)
  have hsw := ha.form hw hB
  have hsa : Jets T 2 false (fun i ↦ s₁ B r (F i)) :=
    (ht.mul hsw).add (hqg.form ht hB)
  have hsb : Jets T 1 false (fun i ↦ s₂ B r (F i)) := ht.mul hl
  have hzc : Jets T 1 false (fun i ↦ z₃ B r (F i)) := ((ht.pow 2).mul ha).smul 2
  have hzb : Jets T 2 false (fun i ↦ z₂ B r (F i)) :=
    (((ht.pow 2).mul ((ht.mul (ht.form hq hB)).smul 2)).add (ha.mul hl)).add
      ((ht.mul (ht.form hqg hB)).smul 2)
  have hza : Jets T 3 false (fun i ↦ z₁ B r (F i)) :=
    (((ht.pow 2).mul (ha.form hq hB)).add (ha.mul hsw)).add (ha.form hqg hB)
  constructor
  · exact ht.value.mul h.value
  · apply (((ht.pow 2).value.mul h.square).add (h.value.mul ha.value)).congr
    filter_upwards [ht.reg,hw.reg] with i h₁ h₂
    exact (multiply_Q h₁ h₂ B).symm
  · apply ((((ht.pow 3).value.mul h.mixed).add (hsb.value.mul h.square)).add
      (hsa.value.mul h.value)).congr
    filter_upwards [ht.reg,hw.reg] with i h₁ h₂
    exact (multiply_S hB h₁ h₂).symm
  apply (((((ht.pow 4).value.mul h.last).add (hzc.value.mul h.mixed)).add
    (hzb.value.mul h.square)).add (hza.value.mul h.value)).congr
  filter_upwards [ht.reg,hw.reg] with i h₁ h₂
  exact (multiply_Z hB h₁ h₂).symm

end Lorentz.Repair

end RobustWave
