module

public import Solution.SplitIdeal

/-! Smooth gauge correction and preservation of both the Dirichlet zero and local nontriviality. -/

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
variable {D' : Parts X}

structure Regular (d : ℕ) {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Vec d) Y]
    (D' : Parts Y) (y : ℝ × Y) : Prop where
  left : Loc d D'.left y
  right : Loc d D'.right y
  a : Loc d D'.a y
  c : Loc d D'.c y

theorem regular_factors (hB : Admissible B) (hr : Loc d r z) (hw : Loc d w z)
    (hh : Loc d h z) (he : Loc d e z) (hp : h z ≠ 0) (hs : size B w h z ≠ 0) :
    Regular d (factors B r w h e) z := by
  obtain ⟨ha,hb,hc,hd⟩ := hr.divided hw hh hB hp hs
  exact ⟨he.mul ha,he.mul hb,(he.mul hc).smul _,(he.mul hd).smul _⟩

theorem Regular.inverse (hD : Regular d D' z) (hB : Admissible B)
    (hg : Loc d g z) (hV : Loc d V z) (hd : D'.jacobian B g z ≠ 0) :
    Loc d (D'.solve₁ B g V) z ∧ Loc d (D'.solve₂ B g V) z := by
  obtain ⟨hl,hr,ha,hc⟩ := hD
  have hq := hg.quad hB
  have hf := hg.defect hV hB
  have hw := hg.adjust ha hc hB
  have h₁ : Loc d (D'.term₁ B g) z :=
    ((hl.add (ha.mul (hq.wave hB))).add
      (hq.mul (ha.wave hB))).add ((ha.form hq hB).smul 2)
  have h₂ : Loc d (D'.term₂ B g V) z :=
    ((((hr.add (ha.mul hf)).add
      ((ha.form hg hB).smul 2)).add ((hc.mul (hq.wave hB)).smul 2)).add
      (hq.mul ((hc.wave hB).sub (hV.mul hc)))).add ((hc.form hq hB).smul 4)
  have h₁₁ : Loc d (m11 B g D'.a) z := Local.one.add (ha.mul hq)
  have h₁₂ : Loc d (m12 B g D'.c) z := hc.mul hq
  have h₂₁ : Loc d (m21 B g D'.a D'.c) z :=
    (hg.linOne ha hw hB).add (hg.linOne ha hg hB)
  have h₂₂ : Loc d (m22 B g D'.a D'.c) z :=
    Local.one.add ((hg.linTwo ha hc hw hB).add (hg.linTwo ha hc hg hB))
  have hm : Loc d (det B g D'.a D'.c) z := (h₁₁.mul h₂₂).sub (h₁₂.mul h₂₁)
  exact ⟨((h₂.mul h₂₁).sub (h₁.mul h₂₂)).div hm hd,
    (((h₁.mul h₁₂).sub (h₂.mul h₁₁)).div hm hd).smul _⟩


theorem Regular.exact (hD : Regular d D' z) (hB : Admissible B)
    (hg : Loc d g z) (hV : Loc d V z) (hd : D'.jacobian B g z ≠ 0) (hv : D'.Valid B g V z) :
    Loc d (D'.solution B g V) z ∧ Loc d (D'.change B g V) z ∧
    box B (D'.solution B g V) z = (V + D'.change B g V) z * D'.solution B g V z := by
  obtain ⟨h₁,h₂⟩ := hD.inverse hB hg hV hd
  have hw := hg.adjust hD.a hD.c hB
  exact ⟨hw.lift h₂,hw.offset h₁ h₂ hB,gauge hw h₂ (hv.adjusted hB hg hD.a hD.c hd)⟩

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem vanishes (B : Body d X) (hr : r z = 0) (w h e V : ℝ × X → ℝ) :
    (factors B r w h e).solution B (r*w) V z = 0 := by
  simp [solution,lift,preliminary,adjust,factors,div₄,hr]

theorem invert_germ (hB : Admissible B) (hg : Loc d g z) (ha : Loc d a z) (hc : Loc d c z)
    (hd : det B g a c z ≠ 0) (hw : adjust B g a c =ᶠ[𝓝 z] 0) : g =ᶠ[𝓝 z] 0 := by
  filter_upwards [hg.eventually_nhds,ha.eventually_nhds,hc.eventually_nhds,hw.eventually_nhds,
    (hg.determinant ha hc hB).reg.continuousAt.eventually_ne hd] with y hy ha' hc' he hd'
  have h₀ : adjust B g a c =ᶠ[𝓝 y] 0 := he
  have h₁ := (row₁ B g a c y).symm.trans h₀.eq_of_nhds
  have h₂ := (row₂ hB (show Loc d g y from hy) ha' hc').symm.trans (G_zero B h₀ _)
  apply (mul_eq_zero.mp (show det B g a c y * g y = 0 from ?_)).resolve_left hd'
  simp only [Pi.zero_apply] at h₁
  simp only [det,Pi.sub_apply,Pi.mul_apply]
  linear_combination m22 B g a c y * h₁ - m12 B g c y * h₂


theorem not_zero (hB : Admissible B) (hr : Loc d r z) (hw : Loc d w z)
    (hD : Regular d D' z) (hz : r z ≠ 0) (hs : size B w h z ≠ 0)
    (hd : D'.jacobian B (r*w) z ≠ 0) (V : ℝ × X → ℝ) :
    ¬ D'.solution B (r*w) V =ᶠ[𝓝 z] 0 := by
  intro he
  have hu : D'.preliminary B (r*w) =ᶠ[𝓝 z] 0 := by
    filter_upwards [he] with y hy
    exact (mul_eq_zero.mp hy).resolve_left (Real.exp_ne_zero _)
  have hv := invert_germ hB (hr.mul hw) hD.a hD.c hd hu
  apply hs
  apply size_of_zero
  filter_upwards [hv,hr.reg.continuousAt.eventually_ne hz] with y hy hr'
  exact (mul_eq_zero.mp hy).resolve_left hr'

end Parts

end Lorentz.Repair

end RobustWave
