module

public import Solution.EndCut

/-! Exact error on an exponential tail relative to the middle of the signed band. -/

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


theorem profile_D (hχ : Sm χ) (p : Tone) :
    deriv (profile p χ) = profile p (fun t ↦ deriv χ t + χ t * (-p.k)) := by
  ext t
  have hd := ((hχ.differentiable (by simp) t).hasDerivAt.mul
    (((hasDerivAt_id' t).const_mul (-p.k)).exp))
  change deriv (χ * fun t ↦ Real.exp (-p.k*t)) t = _
  rw [hd.deriv]
  simp only [profile,mul_one]
  ring

theorem profile_DD (hχ : Sm χ) (p : Tone) (t : ℝ) :
    deriv (deriv (profile p χ)) t =
      (deriv (deriv χ) t - 2*p.k*deriv χ t + p.k^2*χ t) * Real.exp (-p.k*t) := by
  have hd := (contDiff_infty_iff_deriv.mp hχ).2
  have hf : Sm (fun t ↦ deriv χ t + χ t * (-p.k)) := hd.add (hχ.mul contDiff_const)
  have h := (hd.differentiable (by simp) t).hasDerivAt.add
    ((hχ.differentiable (by simp) t).hasDerivAt.mul_const (-p.k))
  have he : deriv (fun t ↦ deriv χ t + χ t * (-p.k)) t =
      deriv (deriv χ) t + deriv χ t * (-p.k) := h.deriv
  rw [profile_D hχ,profile_D hf,profile,he]
  ring

def tailCoef (p : Tone) (r A : ℝ) := p.k^2 - p.m^2/r^2 + p.τ^2 - A

theorem edge_error (hχ : Sm χ) (p : Tone) (r A : ℝ) (x : Cyl) :
    op r (edge χ p) x - A * edge χ p x =
      (deriv (deriv χ) x.1 - 2*p.k*deriv χ x.1 + tailCoef p r A*χ x.1) *
       Real.exp (-p.k*x.1) * Real.cos (p.phase x) := by
  rw [op,edge_rr hχ,edge_side (v := ea) rfl hχ,edge_side (v := et) rfl hχ,profile_DD hχ,
    show p.phase ea = p.m by simp [ea,Tone.phase],
    show p.phase et = p.τ by simp [et,Tone.phase],edge_eq]
  simp only [Pi.mul_apply,Function.comp_apply,profile,tailCoef,div_eq_mul_inv]
  ring

def cutoff (L : ℝ) (t : ℝ) := 1-ramp (t/L)
theorem cutoff_reg (L : ℝ) : Sm (cutoff L) :=
  contDiff_const.sub (ramp_reg.comp (by fun_prop : Sm (fun t : ℝ ↦ t/L)))

variable {L₀ : ℝ}

theorem cutoff_one (hL : 0 < L₀) (hs : s ≤ L₀/4) : cutoff L₀ s = 1 := by
  rw [cutoff,ramp_zero.mpr ((div_le_iff₀ hL).mpr (by linarith)),sub_zero]

theorem cutoff_zero (hL : 0 < L₀) (hs : L₀ ≤ s) : cutoff L₀ s = 0 := by
  rw [cutoff,ramp_one.mpr ((le_div_iff₀ hL).mpr (by linarith)),sub_self]

theorem cutoff_cap (L₀ : ℝ) : ∃ B : ℝ, 1 ≤ B ∧
    ∀ s ∈ Icc 0 L₀, |deriv (cutoff L₀) s| ≤ B ∧ |deriv (deriv (cutoff L₀)) s| ≤ B := by
  have h := (contDiff_infty_iff_deriv.mp (cutoff_reg L₀)).2
  have g := (contDiff_infty_iff_deriv.mp h).2
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := L₀)).exists_bound_of_continuousOn
    h.continuous.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := 0) (b := L₀)).exists_bound_of_continuousOn
    g.continuous.continuousOn
  refine ⟨max 1 (max C D),le_max_left _ _,fun t ht ↦ ?_⟩
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  exact ⟨(hC t ht).trans (le_max_of_le_right (le_max_left _ _)),
    (hD t ht).trans (le_max_of_le_right (le_max_right _ _))⟩

end Layers

end RobustWave
