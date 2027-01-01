module

public import Solution.KernelLower

/-! From the complex radial wave to the real field with the exact frozen scalar sign. The formula for the Lorentz square is obtained from the verified manifold operator. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace StarFront
namespace Kernel
open Real
variable {d k j : ℕ} {y z : ℂ} {s t r a b N : ℝ} {p x : Vec d}
variable {T : ℝ} {w u : ℝ × Vec d}

open Aperture
local notation "Sm" => ContDiff ℝ ∞

open Layer Layers
variable {f g : ℝ × Vec d → ℝ} {F : ℝ × Vec d → ℂ}

def takeRe (F : ℝ × Vec d → ℂ) := Complex.reCLM ∘ F

theorem real_reg (hf : Sm F) : Sm (takeRe F) := Complex.reCLM.contDiff.comp hf

theorem real_D (hf : Sm F) (u : ℝ × Vec d) : δ u (takeRe F) = takeRe (D u F) := by
  funext w
  rw [δ,takeRe,fderiv_comp _ Complex.reCLM.differentiableAt
    (hf.differentiable (by simp) w),ContinuousLinearMap.fderiv]
  rfl

theorem real_box (hf : Sm F) (Ω : Set (Vec d)) :
    Lorentz.box (flat Ω) (takeRe F) = takeRe (box F) := by
  funext w
  rw [← Cut.scalar_pde Ω (real_reg hf),scalar_formula (real_reg hf)]
  simp only [δ₂,real_D hf,real_D (D_reg hf _)]
  simp only [takeRe,Function.comp_apply,
    box,map_sub,map_sum]

theorem local_flat (hf : Sm f) (w : ℝ × Vec d) : Lorentz.Repair.Local (d := d) f w := by
  apply Lorentz.Repair.Local.of_reg
  simpa +instances [← modelWithCornersSelf_prod,chartedSpaceSelf_prod,contMDiff_iff_contDiff]
    using hf

theorem real_form (hf : Sm f) (hg : Sm g) (Ω : Set (Vec d)) (w : ℝ × Vec d) :
    Lorentz.G (flat Ω) f g w =
      (∑ i : Fin d, δ (0,axis i) f w * δ (0,axis i) g w) - δ (1,0) f w * δ (1,0) g w := by
  have he := mem_chart_source (Vec d) w.2
  have h₁ := local_flat hf w
  have h₂ := local_flat hg w
  rw [Lorentz.G,Lorentz.Repair.dot_chart h₁ h₂ _ he,h₁.temporal he,h₂.temporal he]
  simp only [Lorentz.Repair.invComp,flat_metric,inv_one,Matrix.one_apply,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

def core (p : Vec d) (T N : ℝ) := takeRe (wave 0 p T N)

theorem core_reg (p : Vec d) (hT : 0 < T) (N : ℝ) : Sm (core p T N) :=
  real_reg (wave_reg 0 p hT N)

theorem core_eq (hd : 1 ≤ d) (p : Vec d) (hT : 0 < T) (N : ℝ) (Ω : Set (Vec d)) :
    Lorentz.Repair.defect (flat Ω) (core p T N) (fun _ ↦ N^2) =
      takeRe (fun x ↦ -(N:ℂ) * (distC p T x)⁻¹ * endpoint d (N * (T:ℂ)) (argument p T N x) 1) := by
  unfold Lorentz.Repair.defect core
  rw [real_box (wave_reg _ p hT _)]
  funext w
  have he := congrArg Complex.re (equation hd p hT N w)
  rw [Complex.sub_re,← Complex.ofReal_pow,Complex.re_ofReal_mul] at he
  exact he

theorem core_der (p : Vec d) (hT : 0 < T) (N : ℝ) (u w : ℝ × Vec d) :
    δ u (core p T N) w = -N * (wave 1 p T N w * D u (distC p T) w).re := by
  rw [core,real_D (wave_reg 0 p hT _),D_wave _ p hT]
  simp [takeRe]

end Kernel
end StarFront

end RobustWave
