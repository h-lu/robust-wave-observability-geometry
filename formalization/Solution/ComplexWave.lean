module

public import Solution.Strip
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Complex test fields and scalar wave calculus, with spatial compactness uniform in time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Aperture
open Real
open scoped FourierTransform
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {ξ η x : Vec d} {b t : ℝ} {Ω K S : Set (Vec d)}
    {f g : Vec d → ℂ} {u v : ℝ × Vec d → ℂ}
open Layers Layer
variable {e : Vec d} {z : ℝ × Vec d} {r a s m ρ : ℝ}

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F G : E → ℂ}

def D (w : E) (F : E → ℂ) (x : E) := fderiv ℝ F x w

theorem D_reg (hF : Sm F) (w : E) : Sm (D w F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem D_add (hF : Sm F) (hG : Sm G) (w : E) :
    D w (F+G) = D w F + D w G := by
  funext x
  simp only [D,Pi.add_apply,fderiv_add (hF.differentiable (by simp) x)
    (hG.differentiable (by simp) x),add_apply]

theorem D_sub (hF : Sm F) (hG : Sm G) (w : E) :
    D w (F-G) = D w F - D w G := by
  funext x
  simp only [D,Pi.sub_apply,fderiv_sub (hF.differentiable (by simp) x)
    (hG.differentiable (by simp) x),sub_apply]

theorem D_mul (hF : Sm F) (hG : Sm G) (w : E) :
    D w (F*G) = F*D w G + G*D w F := by
  funext x
  simp only [D,Pi.add_apply,Pi.mul_apply,fderiv_mul (hF.differentiable (by simp) x)
    (hG.differentiable (by simp) x),add_apply,smul_apply,smul_eq_mul]

theorem D_mul₂ (hF : Sm F) (hG : Sm G) (w x : E) :
    D w (D w (F*G)) x = D w (D w F) x * G x + F x * D w (D w G) x +
      2 * (D w F x * D w G x) := by
  rw [D_mul hF hG,D_add (show Sm (F*D w G) from hF.mul (D_reg hG w))
    (show Sm (G*D w F) from hG.mul (D_reg hF w)),
    D_mul hF (D_reg hG w),D_mul hG (D_reg hF w)]
  simp only [Pi.add_apply,Pi.mul_apply]
  ring

def cx (F : E → ℝ) : E → ℂ := fun x ↦ (F x : ℂ)

theorem cx_reg {F : E → ℝ} (hF : Sm F) : Sm (cx F) := Complex.ofRealCLM.contDiff.comp hF

theorem D_cx {F : E → ℝ} (hF : Sm F) (w : E) : D w (cx F) = cx (δ w F) := by
  funext x
  change fderiv ℝ (Complex.ofRealCLM ∘ F) x w = _
  rw [fderiv_comp _ Complex.ofRealCLM.differentiableAt (hF.differentiable (by simp) x),
    ContinuousLinearMap.fderiv]
  rfl

end

def box (u : ℝ × Vec d → ℂ) (z : ℝ × Vec d) :=
  (∑ i, D (0,axis i) (D (0,axis i) u) z) - D (1,0) (D (1,0) u) z

theorem box_reg (hu : Sm u) : Sm (box u) :=
  (ContDiff.sum (fun i _ ↦ D_reg (D_reg hu (0,axis i)) _)).sub (D_reg (D_reg hu _) _)

theorem box_cx {F : ℝ × Vec d → ℝ} (hF : Sm F) : box (cx F) = cx (scalarBox F) := by
  funext z
  simp only [box,D_cx hF,D_cx (δ_reg hF _),cx,scalar_formula hF,δ₂]
  push_cast
  rfl

theorem box_mul (hu : Sm u) (hv : Sm v) (z : ℝ × Vec d) :
    box (u*v) z = box u z * v z + u z * box v z +
      2 * ((∑ i, D (0,axis i) u z * D (0,axis i) v z) - D (1,0) u z * D (1,0) v z) := by
  simp only [box,D_mul₂ hu hv,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
  ring

theorem Strip.der (hu : Strip u) (w : ℝ × Vec d) : Strip (D w u) := by
  obtain ⟨S,hS,h⟩ := hu.supp
  refine ⟨D_reg hu.reg w,S,hS,fun t x hx ↦ ?_⟩
  have he : u =ᶠ[𝓝 (t,x)] 0 :=
    ((continuous_snd.tendsto (t,x)).eventually (hS.isClosed.isOpen_compl.eventually_mem hx)).mono
      fun y hy ↦ h y.1 y.2 hy
  simp [D,he.fderiv_eq]

theorem Strip.mul (hu : Strip u) (hv : Sm v) : Strip (u*v) := by
  obtain ⟨S,hS,h⟩ := hu.supp
  exact ⟨hu.reg.mul hv,S,hS,fun t x hx ↦ by simp [h t x hx]⟩

theorem Strip.minus (hu : Strip u) (hv : Strip v) : Strip (u-v) := by
  obtain ⟨S,hS,h⟩ := hu.supp
  obtain ⟨T,hT,h'⟩ := hv.supp
  exact ⟨hu.reg.sub hv.reg,S ∪ T,hS.union hT,fun t x hx ↦ by
    simp only [mem_union,not_or] at hx
    simp [h t x hx.1,h' t x hx.2]⟩

theorem Strip.int (hu : Strip u) (b : ℝ) : Integrable u (slab volume b) := by
  obtain ⟨_,hs,h⟩ := hu.supp
  exact strip_int hu.reg.continuous hs h b


end Aperture

end RobustWave
