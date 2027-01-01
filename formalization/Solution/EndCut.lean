module

public import Solution.Outward

/-! The elementary differentiated tail in a pure mode. Radial derivatives act on the scalar profile and the angular and temporal derivatives on the cosine. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞

open Layer.Table
variable {a : Row} {L : Symbol} {w k l P s r ρ c M η A B K G : ℝ}
  {x y : Cyl} {p q : Tone} {u v : Cyl → ℝ}
variable {e μ R d : ℝ}

variable {χ : ℝ → ℝ} {T D : ℝ}


def edge (χ : ℝ → ℝ) (p : Tone) : Cyl → ℝ :=
  (χ ∘ Prod.fst) * p.model 0 0

theorem δ_first (hχ : Sm χ) (v : Cyl) (x : Cyl) :
    δ v (χ ∘ Prod.fst) x = deriv χ x.1 * v.1 := by
  rw [δ,((hχ.differentiable (by simp) x.1).hasDerivAt.comp_hasFDerivAt
    (f := Prod.fst) x hasFDerivAt_fst).fderiv,smul_apply,smul_eq_mul]
  rfl

theorem δ_cos (p : Tone) (v : Cyl) :
    δ v (fun x ↦ Real.cos (p.phase x)) =
      (fun _ ↦ -p.phase v) * (fun x ↦ Real.sin (p.phase x)) := by
  ext x
  have h : HasFDerivAt p.phase p.phaseL x := p.phaseL.hasFDerivAt
  change fderiv ℝ (Real.cos ∘ p.phase) x v = _
  rw [((Real.hasDerivAt_cos _).comp_hasFDerivAt x h).fderiv,smul_apply,smul_eq_mul]
  change -Real.sin (p.phase x) * p.phase v = -p.phase v * Real.sin (p.phase x)
  ring

theorem δ_sin (p : Tone) (v : Cyl) :
    δ v (fun x ↦ Real.sin (p.phase x)) =
      (fun _ ↦ p.phase v) * (fun x ↦ Real.cos (p.phase x)) := by
  ext x
  have h : HasFDerivAt p.phase p.phaseL x := p.phaseL.hasFDerivAt
  change fderiv ℝ (Real.sin ∘ p.phase) x v = _
  rw [((Real.hasDerivAt_sin _).comp_hasFDerivAt x h).fderiv,smul_apply,smul_eq_mul]
  exact mul_comm _ _

def profile (p : Tone) (χ : ℝ → ℝ) (t : ℝ) := χ t * Real.exp (-p.k*t)

theorem profile_reg (hχ : Sm χ) (p : Tone) : Sm (profile p χ) := by
  unfold profile
  fun_prop

theorem edge_eq (p : Tone) (χ : ℝ → ℝ) :
    edge χ p = (profile p χ ∘ Prod.fst) * (fun x ↦ Real.cos (p.phase x)) := by
  ext x
  simp [edge,profile,Tone.model,mul_assoc]

theorem edge_reg (hχ : Sm χ) (p : Tone) : Sm (edge χ p) :=
  (hχ.comp contDiff_fst).mul (p.model_smooth _ _)

theorem dr_product (hχ : Sm χ) (p : Tone) :
    δ er ((χ ∘ Prod.fst) * (fun x ↦ Real.cos (p.phase x))) =
      (deriv χ ∘ Prod.fst) * (fun x ↦ Real.cos (p.phase x)) := by
  have h : Sm (fun x ↦ Real.cos (p.phase x)) := by unfold Tone.phase; fun_prop
  rw [δ_mul (hχ.comp contDiff_fst) h,δ_cos]
  ext x
  simp [δ_first hχ,Tone.phase,er,mul_comm]

theorem edge_rr (hχ : Sm χ) (p : Tone) (x : Cyl) :
    δ₂ er er (edge χ p) x =
      deriv (deriv (profile p χ)) x.1 * Real.cos (p.phase x) := by
  have h := profile_reg hχ p
  rw [edge_eq,δ₂,dr_product h,dr_product (contDiff_infty_iff_deriv.mp h |>.2)]
  rfl

theorem δ_amplitude {v : Cyl} (h : v.1 = 0) (hχ : Sm χ)
    {f : Cyl → ℝ} (hf : Sm f) :
    δ v ((χ ∘ Prod.fst) * f) = (χ ∘ Prod.fst) * δ v f := by
  rw [δ_mul (hχ.comp contDiff_fst) hf]
  ext x
  simp [δ_first hχ,h]

theorem edge_side {v : Cyl} (h : v.1 = 0) (hχ : Sm χ)
    (p : Tone) (x : Cyl) : δ₂ v v (edge χ p) x = -p.phase v ^ 2 * edge χ p x := by
  have hf : Sm (fun x ↦ Real.cos (p.phase x)) := by unfold Tone.phase; fun_prop
  have hg : Sm (fun x ↦ Real.sin (p.phase x)) := by unfold Tone.phase; fun_prop
  have ha := profile_reg hχ p
  rw [edge_eq,δ₂,δ_amplitude h ha hf,δ_amplitude h ha (δ_reg hf _),δ_cos,
    δ_const_mul hg,δ_sin]
  simp only [Pi.mul_apply]
  ring

end Layers

end RobustWave
