module

public import Solution.SaturatedLength
public import Solution.WallMultiplier

/-! Read an arbitrary wall point and the global strictly outward multiplier in a fixed chart. -/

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


variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem boundary_at (hx : x ∈ (chartAt (Vec d) p).target)
    (hw : (chartAt (Vec d) p).symm x ∈ frontier B.D) : ∃ ρ, Boundary B p ρ x := by
  let q := (chartAt (Vec d) p).symm x
  let T := changeChart (d:=d) p q
  let σ := wallLevel B q
  have ht : x ∈ T.source := ⟨hx,mem_chart_source _ q⟩
  have hs : DefinesWall B q σ := hB.wallLevel_defines hw
  have hr : ∀ᶠ z in 𝓝 x, SmAt (σ ∘ T) z :=
    (T.open_source.eventually_mem ht).mono fun _ h ↦ hs.1.contDiffAt.comp _ (changeChart_smooth h)
  obtain ⟨ρ,hρ,-,hh⟩ := smooth_extension (f:=σ ∘ T) (isCompact_singleton (x:=x))
    (by rintro _ (rfl : _ = x); exact hr)
  have he := hh x (mem_singleton _)
  refine ⟨ρ,hx,hρ,he.eq_of_nhds.trans hs.2.1,?_,?_⟩
  · rw [he.fderiv_eq,fderiv_comp _ (hs.1.differentiable (by simp) _)
      ((changeChart_smooth ht).differentiableAt (by simp))]
    intro hz
    apply hs.2.2.1
    refine ContinuousLinearMap.ext fun w ↦ ?_
    obtain ⟨v,rfl⟩ := (changeChart_bijective ht).2 w
    exact DFunLike.congr_fun hz _
  filter_upwards [he,changeChart_inv ht,(T.continuousAt ht).eventually hs.2.2.2] with z h h' h''
  rw [h,h']
  exact h''

omit hB [MeasurableSpace X] in
theorem spatial_smooth (hm : ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ m)
    (hx : x ∈ (chartAt (Vec d) p).target) :
    SmAt (m ∘ (chartAt (Vec d) p).symm) x := by
  have h := field_reg_at ((chartAt (Vec d) p).map_target hx) (hm _)
  rwa [(chartAt (Vec d) p).right_inv hx] at h

structure Raises (B : Body d X) (m : X → ℝ) : Prop where
  regular : ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ m
  positive : ∀ y ∈ frontier B.D, 0 < normalD B m y

theorem Raises.at_chart (hm : Raises B m) (hb : Boundary B p ρ x) :
    0 < fderiv ℝ (m ∘ (chartAt (Vec d) p).symm) x (unitOut B p ρ x) := by
  let c := chartAt (Vec d) p
  have ht : Boundary B p ρ (c (c.symm x)) := by rw [c.right_inv hb.1]; exact hb
  have he := hB.normalD_chart hb.wall (c.map_target hb.1) (ht.2.1.differentiable (by simp) _)
    ht.2.2.2.1 ht.2.2.1 ht.2.2.2.2 (hm.regular _)
  have hp := hm.positive _ hb.wall
  rw [he,(chartAt (Vec d) p).right_inv hb.1] at hp
  exact hp

theorem raises_exists [T2Space X] [SecondCountableTopology X] : ∃ m, Raises B m := by
  obtain ⟨m,c,hr,hc,h₁⟩ := hB.wall_multiplier
  exact ⟨m,hr,fun x hx ↦ hc.trans_le (h₁ x hx)⟩

end Rays

end RobustWave
