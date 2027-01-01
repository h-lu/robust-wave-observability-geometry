module

public import Solution.SplitGauge

/-! Bounds for the correction with divided jets. There is no inverse wall distance in the estimates. -/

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


namespace Parts

variable {P₀ : ι → Parts X}

structure Rates (B : Body d X) (T : Track d X W) (F V₀ : Family ι X) (P₀ : ι → Parts X) : Prop where
  good : Admissible B
  field : Jets T 1 false F
  background : Jets T 0 false V₀
  left : Jets T 0 true (fun i ↦ (P₀ i).left)
  right : Jets T (-1) true (fun i ↦ (P₀ i).right)
  a : Jets T (-2) true (fun i ↦ (P₀ i).a)
  c : Jets T (-3) true (fun i ↦ (P₀ i).c)

theorem rates_factors (hB : Admissible B) (hr : Jets T 0 false R₀) (hw : Jets T 1 false W₀)
    (hh : Jets T 1 false H) (hp : T.get H =ᶠ[R.l] W.val)
    (hs : UnitAt W 0 (T.get fun i ↦ Repair.size B (W₀ i) (H i)))
    (hv : Jets T 0 false V₀) (he : Jets T 1 true E₀) :
    Rates B T (R₀ * W₀) V₀ (fun i ↦ factors B (R₀ i) (W₀ i) (H i) (E₀ i)) := by
  obtain ⟨ha,hb,hc,hd⟩ := hr.divided hw hh hB (T.weigh hp) hs
  exact ⟨hB,hr.mul hw,hv,he.mul ha,he.mul hb,(he.mul hc).smul _,(he.mul hd).smul _⟩

namespace Rates
variable (hD : Rates B T F V₀ P₀)
include hD

theorem terms :
    Jets T 0 true (fun i ↦ (P₀ i).term₁ B (F i)) ∧
    Jets T (-1) true (fun i ↦ (P₀ i).term₂ B (F i) (V₀ i)) := by
  have hB := hD.good
  have hf := hD.field
  have hq := hf.quad hB
  have hr := (hf.wave hB).sub (hD.background.mul hf)
  have ha := hD.a
  have hc := hD.c
  exact ⟨((hD.left.add (ha.mul (hq.wave hB))).add (hq.mul (ha.wave hB))).add
    ((ha.form hq hB).smul 2),
    ((((hD.right.add (ha.mul hr)).add ((ha.form hf hB).smul 2)).add
      ((hc.mul (hq.wave hB)).smul 2)).add
      (hq.mul ((hc.wave hB).sub (hD.background.mul hc)))).add ((hc.form hq hB).smul 4)⟩

theorem invert : UnitAt W 0 (T.get fun i ↦ (P₀ i).jacobian B (F i)) :=
  (hD.field.entries hD.a hD.c hD.good).difference.near_one

theorem inverse :
    Jets T 0 true (fun i ↦ (P₀ i).solve₁ B (F i) (V₀ i)) ∧
    Jets T (-1) true (fun i ↦ (P₀ i).solve₂ B (F i) (V₀ i)) := by
  have ⟨hl,hr⟩ := hD.terms
  have hm := hD.field.entries hD.a hD.c hD.good
  have hi := hm.difference.restore (Jets.one T)
  have hα := (hr.mul hm.bottom).sub (hl.mul (hm.right.restore (Jets.one T)))
  have hβ := (hl.mul hm.top).sub (hr.mul (hm.left.restore (Jets.one T)))
  exact ⟨hα.div hi hD.invert, (hβ.div hi hD.invert).smul (1/2)⟩

theorem pre : Jets T 1 true ((fun i ↦ (P₀ i).preliminary B (F i)) - F) :=
  hD.field.adjust hD.a hD.c hD.good

theorem shift : Jets T 0 true (fun i ↦ (P₀ i).change B (F i) (V₀ i)) := by
  have hw := hD.pre.restore hD.field
  have ⟨hα,hβ⟩ := hD.inverse
  have hφ := hβ.mul hw
  exact ((hα.neg.add ((hw.form hβ hD.good).smul 2)).add (hφ.wave hD.good)).add (hφ.quad hD.good)

theorem move : Jets T 1 true ((fun i ↦ (P₀ i).solution B (F i) (V₀ i)) - F) := by
  have hw := hD.pre.restore hD.field
  have hφ := hD.inverse.2.mul hw
  apply ((hφ.exp_sub_one.mul hw).add hD.pre).congr
  exact Eventually.of_forall fun i ↦ Eventually.of_forall fun y ↦ by
    simp only [Parts.solution,lift,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.one_apply]
    ring

end Rates
end Parts

end Lorentz.Repair

end RobustWave
