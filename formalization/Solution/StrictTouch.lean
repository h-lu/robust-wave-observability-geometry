module

public import Solution.OpenTilt
public import Solution.ExpTest

/-! Strict quadratic upper tests for a negative side, keeping the first derivative and the chosen good light direction. -/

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

variable {I : Set ℝ} {H₀ : Tile B} {a₁ : ℝ} {r₀ : X}
variable {up : Prop} {y₀ : ℝ × X} {t₀ : ℝ}
variable {h : ℝ} {α : (ℝ × X) × Vec d} {y₁ : ℝ × X}
    {E : Set (ℝ × X)} {f : Site d → ℝ} {ξ : ℝ} {D : Set X}

variable {a₀ : Spot d X}

variable {a' k : Vec d →L[ℝ] ℝ} {n : Vec d} {d₀ : Vec d → ℝ}
   {H' : TwoForm (Site d)} {f₀ : Site d → ℝ} {V₀ : Vec d → Vec d}
   {l₀ : Cov d} {z' : Site d}


theorem slant_hess (B : Body d X) (p : X) (hf : ContDiffAt ℝ 2 f z) (w : Vec d) :
    hess B p f z (nullV w) (nullV w) =
      TestValue B p z.2 (fderiv ℝ f z) (fderiv ℝ (fderiv ℝ f) z) w := by
  rw [hess,c2_second hf]
  rfl

theorem Slants.strict (hf : Slants B p up f z) (hz : f z=0) :
    ∃ F : Site d → ℝ, Sm F ∧ F z = 0 ∧ Slants B p up F z ∧
      ∀ᶠ y in 𝓝 z, y ≠ z → F y ≤ 0 → f y < 0 := by
  obtain ⟨ho,ht,v,hv,hn⟩ := hf.2
  rw [←slant_hess B p hf.1] at hn
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), hess B p (strictModel f z (-t)) z (nullV v) (nullV v) < 0 := by
    simp_rw [strictModel_hess B p hf.1]
    have hd : Continuous (fun t ↦ hess B p f z (nullV v) (nullV v) -
        -t*hess B p (penalty z) z (nullV v) (nullV v)) := by fun_prop
    exact mem_nhdsWithin_of_mem_nhds (hd.continuousAt.eventually
      (gt_mem_nhds (by simpa using hn)))
  obtain ⟨t,he',ht'⟩ := (he.and self_mem_nhdsWithin).exists
  have hr : ContDiffAt ℝ 2 (strictModel f z (-t)) z :=
    (strictModel_smooth _ _ _).contDiffAt.of_le (by simp)
  have hp : 0<t := ht'
  refine ⟨_,strictModel_smooth f z (-t),strictModel_center _ _ _,⟨hr,?_⟩,?_⟩
  · rw [slant_hess B p hr] at he'
    rw [strictModel_deriv hf.1] at he'
    rw [strictModel_deriv hf.1]
    exact ⟨ho,ht,v,hv,he'⟩
  filter_upwards [quadraticPart_error hf.1 (half_pos hp)] with y hy hn hh
  have hu := (abs_le.mp hy).2
  have hm := mul_le_mul_of_nonneg_left (penalty_norm z y) (half_pos hp).le
  simp only [strictModel,vary,neg_neg] at hh
  linarith [mul_pos hp (penalty_pos hn)]

end Rays

end RobustWave
