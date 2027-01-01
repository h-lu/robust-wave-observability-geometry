module

public import Solution.GlueProfile
public import Solution.Patch
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Localization of a smooth germ by a manifold bump and invariance of the signs under local equality. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {H E F W G : Set (ℝ × X)}
    {p : X} {b t : ℝ} {ρ : Vec d → ℝ}

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {x : X} {y : Vec d}
variable {z : ℝ × X} {f g : ℝ × X → ℝ}

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]

omit [MeasurableSpace X] [T2Space X] in
theorem localField_germ (he : f =ᶠ[𝓝 z] g) :
    localField z.2 f =ᶠ[𝓝 (coord (d := d) z.2 z)] localField z.2 g := by
  have h : decode z.2 (coord (d := d) z.2 z) = z := by simp [decode,coord]
  have hc : ContinuousAt (decode (d := d) z.2) (coord z.2 z) :=
    (decode_regular (mem_chart_target _ _)).continuousAt
  exact hc.eventually (show ∀ᶠ x in 𝓝 (decode z.2 (coord (d := d) z.2 z)), f x = g x by
    rwa [h])

omit [T2Space X] in
theorem Lit.congr (hl : Lit B f z) (he : f =ᶠ[𝓝 z] g) : Lit B g z := by
  intro v hv
  exact (hl v hv).trans_eq (hess_congr (localField_germ he) _ _ _ _)

omit [T2Space X] in
theorem Inward.congr (hi : Inward B f z) (he : f =ᶠ[𝓝 z] g) : Inward B g z := by
  intro ρ hρ
  exact (DFunLike.congr_fun (localField_germ (d := d) he).fderiv_eq _).symm.trans_lt (hi ρ hρ)

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] in
theorem bump_at {P : ℝ × X → Prop} (h : ∀ᶠ x in 𝓝 z, P x) :
    ∃ χ : SmoothBumpFunction (Iₛ d) z, ∀ x ∈ tsupport χ, P x := by
  obtain ⟨χ,_,hh⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := Iₛ d) z).mem_iff.mp h
  exact ⟨χ,fun x hx ↦ hh hx⟩

omit [MeasurableSpace X] [T2Space X] [IsManifold (Iₑ d) ∞ X] in
theorem bump_support {χ : SmoothBumpFunction (Iₛ d) z} {x : ℝ × X}
    (h : χ x ≠ 0) : x ∈ tsupport χ :=
  subset_closure (show x ∈ Function.support χ from h)

omit [MeasurableSpace X] in
theorem bump_cut (χ : SmoothBumpFunction (Iₛ d) z)
    (hf : ∀ x ∈ tsupport χ, ContMDiffAt (Iₛ d) 𝓘(ℝ, ℝ) ∞ f x) :
    ContMDiff (Iₛ d) 𝓘(ℝ, ℝ) ∞ (fun x ↦ χ x * f x) := by
  refine contMDiff_of_tsupport fun x hx ↦ ?_
  have hh : x ∈ tsupport χ := tsupport_smul_subset_left (f := (χ : ℝ × X → ℝ)) (g := f) hx
  exact χ.contMDiffAt.smul (hf x hh)

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem smooth_of_global (B : Body d X) (b : ℝ)
    (hf : ContMDiff (Iₛ d) 𝓘(ℝ, ℝ) ∞ f) : Smooth B b f :=
  ⟨univ,isOpen_univ,subset_univ _,hf.contMDiffOn⟩

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem profile_local {x : ℝ × X} (hf : ContMDiffAt (Iₛ d) 𝓘(ℝ, ℝ) ∞ f x) (α : ℝ) :
    ContMDiffAt (Iₛ d) 𝓘(ℝ, ℝ) ∞ (profile α ∘ f) x :=
  ((contMDiff_iff_contDiff.mpr (profile_smooth α)) _).comp x hf

end RobustWave
