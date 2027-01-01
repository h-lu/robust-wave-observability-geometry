module

public import Solution.ColumnNorms

/-! Exact translation identities in time and locality on the closed spatial body. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer Rays Rays.Divide
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X]
  {hB : Admissible B} {p q : X}
local notation "V" => Vec (d+1)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Nice" => ContMDiff Iₘ Iᵣ ∞
local notation "cₚ" => chartAt (Vec (d+1)) p
variable {f g u v R : Vec (d+1) → ℝ} {x y z : Vec (d+1)} {a b r : X → ℝ}
  {P : Model (d+1)} {k : ℕ}
open Lorentz.Repair Measurement
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Reg" => ContMDiff Iₛ Iᵣ ∞
variable {a₁ b₁ u₁ : ℝ × X → ℝ} {t l N : ℝ} {m : ℕ} {L : Directions (d+1) m}
  {F : Measurement.Frame (d+1) m} {ρ : Vec (d+1) → ℝ}


def cutSpace (χ : X → ℝ) (a : ℝ × X → ℝ) (t : ℝ) := fixed χ * delayed t a

omit [MeasurableSpace X] [IsManifold Iₘ ∞ X] in
theorem delayed_reg (ha : Reg a₁) (t : ℝ) : Reg (delayed t a₁) :=
  ha.comp ((contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd)

omit [MeasurableSpace X] [IsManifold Iₘ ∞ X] in
theorem cut_reg (h : Nice a) (ha : Reg a₁) (t : ℝ) : Reg (cutSpace a a₁ t) :=
  (h.comp contMDiff_snd).mul (delayed_reg ha t)

omit [MeasurableSpace X] [IsManifold Iₘ ∞ X] in
theorem dt_delayed (ha : Reg a₁) (t : ℝ) : dt (delayed t a₁) = delayed t (dt a₁) := by
  ext1 z
  have h := (time_hasDeriv ha (z.1-t) z.2).comp z.1
    ((hasDerivAt_id' z.1).sub_const t)
  exact h.deriv.trans (mul_one _)

theorem Equation.delayed (he : Equation B N a₁ u₁) (ha : Reg a₁) (t : ℝ) :
    Equation B N (Recovery.delayed t a₁) (Recovery.delayed t u₁) := by
  intro z hz
  rw [Lorentz.Repair.defect,Pi.sub_apply,Lorentz.box,dt_delayed ha,dt_delayed (dt_reg ha)]
  exact he (z.1-t,z.2) hz

theorem Equation.congr (he : Equation B N a₁ u₁) (hB : Admissible B)
    (hb : Reg b₁) (hu : Reg u₁)
    (hh : ∀ t, ∀ x ∈ B.D, b₁ (t,x) = a₁ (t,x)) : Equation B N b₁ u₁ := by
  have hc : Continuous (Lorentz.Repair.defect B b₁ (fun _ ↦ N^2+1)) :=
    ((Lorentz.box_reg hB hb).sub (contMDiff_const.mul hb)).continuous
  rintro ⟨t,q⟩ hq
  have hi : q ∈ closure (interior B.D) := by rw [hB.2.2.2.1];exact hq
  have hz : (t,q) ∈ closure (Prod.snd ⁻¹' interior B.D : Set (ℝ × X)) :=
    closure_mono (image_subset_iff.mpr (show interior B.D ⊆
      (fun x ↦ (t,x)) ⁻¹' Prod.snd ⁻¹' interior B.D from fun _ h ↦ h))
      (mem_closure_image (continuous_const.prodMk continuous_id').continuousAt hi)
  refine Set.EqOn.closure (s:=Prod.snd ⁻¹' interior B.D) ?_ hc hu.continuous hz
  intro z hz
  have hg : b₁ =ᶠ[𝓝 z] a₁ := (continuousAt_snd.eventually
    (isOpen_interior.eventually_mem hz)).mono fun _ h ↦ hh _ _ (interior_subset h)
  rw [←he z (interior_subset hz),Lorentz.Repair.defect,Lorentz.Repair.defect,
    Pi.sub_apply,Pi.sub_apply,Pi.mul_apply,Pi.mul_apply,hg.eq_of_nhds,(box_germ B hg).eq_of_nhds]

end Recovery

end RobustWave
