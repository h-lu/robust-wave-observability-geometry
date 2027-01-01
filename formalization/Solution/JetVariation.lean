module

public import Solution.WallRaise

/-! Continuous dependence of both Fréchet derivatives on a vanishing smooth variation and a moving point. -/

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
variable {z : Site d} {j : Joint d} {l : Cov d} {q : Jet d}
  {a : Data d} {ρ : Vec d → ℝ} {b C : ℝ} {S F : Set (ℝ × X)}
  {U V : Set (Site d)} {H : TwoForm (Site d)} {G : TwoForm (Joint d)}

variable {r : ℝ × X} {g : X → X × ℝ} {M : ℝ → Set ((ℝ × X) × (ℝ × X) × ℝ × X)}
    {K L R T : Set (ℝ × X)}
open WallChart

variable {Φ : (ℝ × X) × (ℝ × X) → ℝ} {i : (ℝ × X) × (ℝ × X)}
    {φ : Joint d → ℝ}

open Profile
variable {τ : TimeCost} {A : Flight B p x} {e θ : ℝ} {m : X → ℝ} {L₀ : X × X → ℝ}
    {J₀ : Joint d → ℝ} {P : Grid B} {η : ℝ}


section
variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y]
    {a : Y} {u : Y → E} {r : Y → ℝ} {f h : E → ℝ}

theorem jet_add {P Q : Y → F} (hp : ContinuousAt P a) (hq : ContinuousAt Q a)
    (hr : ContinuousAt r a) : ContinuousAt (fun y ↦ P y + r y • Q y) a := hp.add (hr.smul hq)

theorem vary_jets (hf : SmAt f (u a)) (hh : SmAt h (u a)) (hu : ContinuousAt u a)
    (hr : ContinuousAt r a) :
    ContinuousAt (fun y ↦ fderiv ℝ (vary (r y) f h) (u y)) a ∧
    ContinuousAt (fun y ↦ fderiv ℝ (fderiv ℝ (vary (r y) f h)) (u y)) a := by
  have h₁ := hf.fderiv_right (m:=∞) (by simp)
  have h₂ := hh.fderiv_right (m:=∞) (by simp)
  have he : ∀ᶠ y in 𝓝 a, ContDiffAt ℝ 2 f (u y) ∧ ContDiffAt ℝ 2 h (u y) :=
    hu.eventually (((hf.of_le (by simp : (2:ℕ∞ω) ≤ (∞ : ℕ∞ω))).eventually (by simp)).and
      ((hh.of_le (by simp)).eventually (by simp)))
  constructor
  · apply (jet_add (h₁.continuousAt.comp hu) (h₂.continuousAt.comp hu) hr).congr
    filter_upwards [he] with y hy
    exact ContinuousLinearMap.ext fun v ↦ (vary_diff (hy.1.differentiableAt (by norm_num))
      (hy.2.differentiableAt (by norm_num)) _ v).symm
  apply (jet_add ((h₁.fderiv_right (m:=∞) (by simp)).continuousAt.comp hu)
    ((h₂.fderiv_right (m:=∞) (by simp)).continuousAt.comp hu) hr).congr
  filter_upwards [he] with y hy
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  have ht := vary_second hy.1 hy.2 (r y) v w
  rw [c2_second (vary_regular hy.1 hy.2 _),c2_second hy.1,c2_second hy.2] at ht
  exact ht.symm
end

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem Flight.Controlled.around (h : A.Controlled (spatial d j) C)
    (ht : SmAt τ (temporal d j)) (hm : Raises B m)
    (hτ : Transfers τ (2*C) j.1.1 j.2.1)
    (hz : together A.action τ j = 0) :
    ∀ᶠ a in 𝓝 ((0:ℝ),j), srcCov (fderiv ℝ (adjusted A τ m a.1) a.2) ≠ 0 ∧
      Links B p a.2 (fderiv ℝ (adjusted A τ m a.1) a.2)
        (fderiv ℝ (fderiv ℝ (adjusted A τ m a.1)) a.2) := by
  have hx := h.2.1.close.sources.1
  have hy := h.2.1.close.sources.2
  have he : adjusted A τ m 0 = together A.action τ := by ext; simp [adjusted,vary]
  let P := fun a : ℝ × Joint d ↦ fderiv ℝ (adjusted A τ m a.1) a.2
  let Q := fun a : ℝ × Joint d ↦ fderiv ℝ (fderiv ℝ (adjusted A τ m a.1)) a.2
  have hc : ContinuousAt P (0,j) ∧ ContinuousAt Q (0,j) :=
    vary_jets (a:=((0:ℝ),j)) (u:=Prod.snd) (together_reg (h.2.1.close.reg hB) ht)
      (hm.smooth hx hy) continuousAt_snd continuousAt_fst
  have hn : srcCov (P (0,j)) ≠ 0 := by
    dsimp only [P]
    rw [he]
    exact h.nonzero hB ht hτ hz
  have hl : Links B p j (P (0,j)) (Q (0,j)) := by
    dsimp only [P,Q]
    rw [he]
    exact h.links hB ht hτ hz
  exact ((src_cont hc.1).eventually (isOpen_ne.mem_nhds hn)).and
    (Links.around (L:=Prod.snd) (a₀:=((0:ℝ),j)) hB hl hx hy continuousAt_snd hc.1 hc.2)

end Rays

end RobustWave
