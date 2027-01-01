module

public import Solution.WaveGrades

/-! The four normalized generators and their weighted duals. The size lower bound is kept distinct from the hypotheses on the small defect. -/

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

namespace Repair
variable {f h l c e k u₀ : ℝ × X → ℝ}

local notation "Loc" m:max b:max c:max => Local (d := m) b c
variable [T2Space X]

variable {ι : Type*} {R : Scale ι} {W : Weight R}
  {e₁ e₂ e₃ : ℤ} {c₁ c₂ : Bool} {m n₀ : ℕ}
variable {F H U₀ A₀ V₀ C D : Family ι X}

variable {T : Track d X W}

structure Data (B : Body d X) (T : Track d X W) (F H V₀ : Family ι X) : Prop where
  good : Admissible B
  field : Jets T 1 false F
  weight : Jets T 1 false H
  evaluates : T.get H =ᶠ[R.l] W.val
  background : Jets T 0 false V₀
  residual : Jets T 1 true (fun i ↦ defect B (F i) (V₀ i))
  nonsingular : UnitAt W 0 (T.get fun i ↦ size B (F i) (H i))

theorem Jets.size (hf : Jets T 1 false F) (hh : Jets T 1 false H)
    (hw : UnitAt W 1 (T.get H)) (hB : Admissible B) :
    Jets T 0 false (fun i ↦ Repair.size B (F i) (H i)) := by
  have hq := hf.quad hB
  have hs := hf.form hq hB
  have hz := hq.quad hB
  have hx₁ := (hf.div hh hw).pow 2
  have hx₂ := (hq.div (hh.pow 2) (hw.pow 2)).pow 2
  have hx₃ := (hs.div (hh.pow 3) (hw.pow 3)).pow 2
  have hx₄ := (hz.div (hh.pow 4) (hw.pow 4)).pow 2
  exact ((hx₁.add hx₂).add hx₃).add hx₄

theorem Jets.dual (hf : Jets T 1 false F) (hh : Jets T 1 false H)
    (hw : UnitAt W 1 (T.get H)) (hB : Admissible B)
    (hs : UnitAt W 0 (T.get fun i ↦ Repair.size B (F i) (H i))) (j : ℕ) {A₀ : Family ι X}
    (hv : Jets T (j:ℤ) false A₀) :
    Jets T (-(j:ℤ)) false (fun i ↦ Repair.dual B (F i) (H i) (A₀ i) j) := by
  have hd := hf.size hh hw hB
  have hg := hh.pow j
  have hu := hw.pow j
  exact ((hv.div hg hu).div (hg.mul hd) (hu.mul hs)).cast (by simp)

namespace Data

theorem coefs (hD : Data B T F H V₀) :
    Jets T (-2) true (fun i ↦ coefA B (F i) (H i) (V₀ i)) ∧
    Jets T (-3) true (fun i ↦ coefB B (F i) (H i) (V₀ i)) := by
  have hq := hD.field.quad hD.good
  have hdu := hD.field.dual hD.weight (T.weigh hD.evaluates) hD.good hD.nonsingular
  have h₃ := hdu 3 (hD.field.form hq hD.good)
  have h₄ := hdu 4 (hq.quad hD.good)
  exact ⟨(hD.residual.mul h₃).smul (-1/2),(hD.residual.mul h₄).smul (-1/2)⟩

theorem idealBounds (hD : Data B T F H V₀) (ha : Jets T (-2) true A₀)
    (hc : Jets T (-3) true C) :
    Jets T 0 true (fun i ↦ first B (F i) (H i) (V₀ i) (A₀ i)) ∧
    Jets T (-1) true (fun i ↦ second B (F i) (H i) (V₀ i) (A₀ i) (C i)) := by
  have hB := hD.good
  have hf := hD.field
  have hq := hf.quad hB
  have hdu := hf.dual hD.weight (T.weigh hD.evaluates) hB hD.nonsingular
  have h₁ := hdu 1 hf
  have h₂ := hdu 2 hq
  have hr := hD.residual
  exact ⟨(((hr.mul h₁).add (ha.mul (hq.wave hB))).add (hq.mul (ha.wave hB))).add
    ((ha.form hq hB).smul 2),
    (((((hr.mul h₂).add (ha.mul hr)).add ((ha.form hf hB).smul 2)).add
      ((hc.mul (hq.wave hB)).smul 2)).add
      (hq.mul ((hc.wave hB).sub (hD.background.mul hc)))).add ((hc.form hq hB).smul 4)⟩
end Data

theorem Jets.adjust (hf : Jets T 1 false F) (ha : Jets T (-2) true A₀)
    (hc : Jets T (-3) true C) (hB : Admissible B) :
    Jets T 1 true ((fun i ↦ Repair.adjust B (F i) (A₀ i) (C i)) - F) := by
  have hq := hf.quad hB
  have hh := (ha.mul (hf.mul hq)).add (hc.mul (hq.mul hq))
  apply hh.congr
  exact Eventually.of_forall fun i ↦ Eventually.of_forall fun y ↦ by
    simp only [Repair.adjust,Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
    ring

theorem Jets.linOne (hf : Jets T 1 false F) (ha : Jets T (-2) true A₀)
    (hh : Jets T 1 false H) (hB : Admissible B) :
    Jets T 1 true (fun i ↦ Repair.linOne B (F i) (A₀ i) (H i)) := by
  have hq := hf.quad hB
  exact (ha.mul (hq.form hh hB)).add (hq.mul (ha.form hh hB))

theorem Jets.linTwo (hf : Jets T 1 false F) (ha : Jets T (-2) true A₀)
    (hc : Jets T (-3) true C) (hh : Jets T 1 false H) (hB : Admissible B) :
    Jets T 0 true (fun i ↦ Repair.linTwo B (F i) (A₀ i) (C i) (H i)) := by
  have hq := hf.quad hB
  exact ((ha.mul (hf.form hh hB)).add ((hc.mul (hq.form hh hB)).smul 2)).add
    (hq.mul (hc.form hh hB))

end Repair

end Lorentz

end RobustWave
