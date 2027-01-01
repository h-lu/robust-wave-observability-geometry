module

public import Solution.DefectDescent
public import Solution.GeneratorLower

/-! A rapid perturbation preserves quantitative invertibility for the entire four-generator system. -/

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


theorem Local.sub_form (hf : Loc d f z) (hg : Loc d g z) (B : Body d X) (r : ℝ × X → ℝ) :
    G B (f-g) r z = G B f r z - G B g r z := by
  have hh := (hf.sub hg).add_form hg B r
  rw [sub_add_cancel] at hh
  exact eq_sub_of_add_eq hh.symm

theorem Jets.form_diff (hf : Jets T e₁ false F) (hh : Jets T e₁ true (H-F))
    (hg : Jets T e₂ false A₀) (hc : Jets T e₂ true (C-A₀)) (hB : Admissible B) :
    Jets T (e₁+e₂) true ((fun i ↦ G B (H i) (C i)) - (fun i ↦ G B (F i) (A₀ i))) := by
  have h₁ := hh.restore hf
  have h₂ := hc.restore hg
  apply ((hh.form h₂ hB).add (show Jets T (e₁+e₂) true (fun i ↦ G B (C i - A₀ i) (F i)) from
    (hc.form hf hB).cast (add_comm _ _))).congr
  filter_upwards [hf.reg,hg.reg,h₁.reg,h₂.reg] with i hi hj hi' hj'
  filter_upwards [hi.eventually_nhds,hj.eventually_nhds,hi'.eventually_nhds,
    hj'.eventually_nhds] with y hy hz hy' hz'
  change G B (H i - F i) (C i) y + G B (C i - A₀ i) (F i) y =
    G B (H i) (C i) y - G B (F i) (A₀ i) y
  rw [Local.sub_form hy' hy,Local.sub_form hz' hz,G_symm B (C i) (F i),
    G_symm B (A₀ i) (F i)]
  ring

omit [MeasurableSpace X] [T2Space X] in
theorem Jets.normsq_diff (hf : Jets T e₁ false F) (hh : Jets T e₁ true (H-F))
    (hg : Jets T e₁ false A₀) (hu : UnitAt W e₁ (T.get A₀)) :
    Jets T 0 true ((H/A₀)^2-(F/A₀)^2) := by
  have h₁ := hh.restore hf
  apply (((hh.div hg hu).mul ((h₁.div hg hu).add (hf.div hg hu))).cast
    (show e₁ - e₁ + (e₁ - e₁) = 0 by simp)).congr
  exact Eventually.of_forall fun i ↦ Eventually.of_forall fun y ↦ by
    simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.div_apply,Pi.add_apply,sub_div]
    ring

theorem stable_four (hf : Jets T 1 false F) (hh : Jets T 1 true (H-F))
    (hg : Jets T 1 false A₀) (hu : UnitAt W 1 (T.get A₀)) (hB : Admissible B)
    (hs : UnitAt W 0 (T.get fun i ↦ size B (F i) (A₀ i))) :
    UnitAt W 0 (T.get fun i ↦ size B (H i) (A₀ i)) := by
  have hq := hf.quad hB
  have he := hf.quad_diff hh hB
  have h₁ := hf.normsq_diff hh hg hu
  have h₂ := hq.normsq_diff he (hg.pow 2) (hu.pow 2)
  have h₃ := (hf.form hq hB).normsq_diff (hf.form_diff hh hq he hB) (hg.pow 3) (hu.pow 3)
  have h₄ := (hq.quad hB).normsq_diff (hq.form_diff he hq he hB) (hg.pow 4) (hu.pow 4)
  apply hs.stable
  apply (((h₁.add h₂).add h₃).add h₄).value.rap.congr
  exact Eventually.of_forall fun i ↦ by
    simp only [Track.get,size,Q,S,Z,Pi.pow_apply,Pi.div_apply,Pi.add_apply,Pi.sub_apply]
    ring

end Lorentz.Repair

end RobustWave
