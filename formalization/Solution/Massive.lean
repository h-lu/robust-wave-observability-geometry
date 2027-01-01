module

public import Solution.ClipJets

/-! The massive residual with the frozen sign. Passage to real columns commutes with the operator. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {Ω : Set (Vec d)} {f g : Flat d → ℝ} {N a : ℝ} {z : Flat d}

open StarFront
def kg (Ω : Set (Vec d)) (N : ℝ) (f : Flat d → ℝ) := defect (flat Ω) f (fun _ ↦ N^2)

theorem kg_congr (Ω : Set (Vec d)) (N : ℝ) (h : f =ᶠ[𝓝 z] g) :
    kg Ω N f =ᶠ[𝓝 z] kg Ω N g :=
  (box_germ (flat Ω) h).sub ((EventuallyEq.refl _ _).mul h)

theorem kg_scale (Ω : Set (Vec d)) (N a : ℝ) (hf : Sm f) :
    kg Ω N (a • f) = a • kg Ω N f := by
  have h := Lorentz.box_scale (flat Ω) (a:=f) (by
    simpa +instances [←modelWithCornersSelf_prod,chartedSpaceSelf_prod,contMDiff_iff_contDiff] using hf) a
  change Lorentz.box (flat Ω) (fun z ↦ a*f z) - _ = _
  rw [h]
  funext z
  simp only [kg,defect,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem kg_zero (Ω : Set (Vec d)) (N : ℝ) : kg Ω N 0 = 0 := by
  simpa only [zero_smul] using kg_scale Ω N 0 (f:=fun _ ↦ 1) contDiff_const

theorem kg_add (Ω : Set (Vec d)) (N : ℝ) (hf : Sm f) (hg : Sm g) :
    kg Ω N (f+g) = kg Ω N f + kg Ω N g := by
  funext z
  simp only [kg,defect,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,
    (Kernel.local_flat hf z).add_wave (Kernel.local_flat hg z)]
  ring

theorem kg_sum {α : Type*} (Ω : Set (Vec d)) (N : ℝ)
    {s : Finset α} {F : α → Flat d → ℝ} (h : ∀ i ∈ s, Sm (F i)) :
    kg Ω N (∑ i ∈ s, F i) = ∑ i ∈ s, kg Ω N (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [kg_zero]
  | insert i s hi ih =>
    have hs (j) (hj : j ∈ s) := h j (Finset.mem_insert_of_mem hj)
    have hsum : Sm (∑ j ∈ s, F j) := by
      rw [show (∑ j ∈ s, F j) = fun x ↦ ∑ j ∈ s, F j x by funext x; simp]
      exact ContDiff.sum hs
    rw [Finset.sum_insert hi,Finset.sum_insert hi,kg_add _ _ (h i (by simp))
      hsum,ih hs]

open Aperture Layers
theorem proj_D {F : Flat d → ℂ} (hF : Sm F) (L : ℂ →L[ℝ] ℝ) (u : Flat d) :
    δ u (L ∘ F) = L ∘ D u F := by
  funext z
  rw [δ,fderiv_comp _ L.differentiableAt (hF.differentiable (by simp) z),ContinuousLinearMap.fderiv]
  rfl

theorem kg_proj {F : Flat d → ℂ} (hF : Sm F) (L : ℂ →L[ℝ] ℝ) (Ω : Set (Vec d)) (N : ℝ) :
    kg Ω N (L ∘ F) = L ∘ error N F := by
  have h : Lorentz.box (flat Ω) (L ∘ F) = L ∘ Aperture.box F := by
    funext w
    rw [←Cut.scalar_pde Ω (L.contDiff.comp hF),scalar_formula (L.contDiff.comp hF)]
    simp only [δ₂,proj_D hF,proj_D (D_reg hF _)]
    simp only [Function.comp_apply,Aperture.box,map_sub,map_sum]
  rw [kg,defect,h]
  funext z
  simp only [error,Function.comp_apply,map_sub,Pi.sub_apply,Pi.mul_apply,
    ←Complex.ofReal_pow,←Complex.real_smul,map_smul,smul_eq_mul]

end Packet

end RobustWave
