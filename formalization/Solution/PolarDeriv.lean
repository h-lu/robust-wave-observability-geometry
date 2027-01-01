module

public import Solution.PolarPlane

/-! Directional derivatives of the forward polar map and the second-order chain rule. -/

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

variable {χ : ℝ → ℝ} {T D L₀ : ℝ}


theorem second_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {g : E → Cyl} (hu : ContDiffAt ℝ ∞ u (g x)) (hg : ContDiffAt ℝ ∞ g x) (v : E) :
    δ₂ v v (u ∘ g) x = δ₂ (fderiv ℝ g x v) (fderiv ℝ g x v) u (g x) +
      fderiv ℝ u (g x) (fderiv ℝ (fun y ↦ fderiv ℝ g y v) x v) :=
  c2_chain (hu.of_le (by simp)) (hg.of_le (by simp)) v v

theorem pol_reg : Sm pol := by unfold pol; fun_prop

def pr (x : Cyl) : Cyl := (cos x.2.1,sin x.2.1,0)
def pa (x : Cyl) : Cyl := (-(x.1 * sin x.2.1),x.1 * cos x.2.1,0)

theorem pr_decomp (x : Cyl) : pr x = cos x.2.1 • er + sin x.2.1 • ea := by
  ext <;> simp [pr,er,ea]

theorem pa_decomp (x : Cyl) : pa x = -(x.1*sin x.2.1) • er + (x.1*cos x.2.1) • ea := by
  ext <;> simp [pa,er,ea]

theorem pol_diff (x v : Cyl) :
    fderiv ℝ pol x v = (cos x.2.1*v.1 + x.1*(-sin x.2.1*v.2.1),
      sin x.2.1*v.1+x.1*(cos x.2.1*v.2.1),v.2.2) := by
  have hr := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
  have ha := (hasFDerivAt_fst (𝕜 := ℝ) (p := x.2)).comp x hasFDerivAt_snd
  have ht := (hasFDerivAt_snd (𝕜 := ℝ) (p := x.2)).comp x hasFDerivAt_snd
  have h := (hr.mul ha.cos).prodMk ((hr.mul ha.sin).prodMk ht)
  unfold pol
  erw [h.fderiv]
  simp [add_comm]

theorem pol_r (x : Cyl) : fderiv ℝ pol x er = pr x := by
  simp [pol_diff,pr,er]

theorem pol_a (x : Cyl) : fderiv ℝ pol x ea = pa x := by
  simp [pol_diff,pa,ea]

theorem pol_t : Carries pol et et :=
  ⟨pol_reg,fun x ↦ by simp [pol_diff,et]⟩

theorem pr_diff (x : Cyl) : fderiv ℝ pr x er = 0 := by
  have ha := (hasFDerivAt_fst (𝕜 := ℝ) (p := x.2)).comp x hasFDerivAt_snd
  have h := ha.cos.prodMk (ha.sin.prodMk (hasFDerivAt_const (0 : ℝ) x))
  unfold pr
  erw [h.fderiv]
  ext <;> simp [er]

theorem pa_diff (x : Cyl) : fderiv ℝ pa x ea = (-x.1) • pr x := by
  have hr := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
  have ha := (hasFDerivAt_fst (𝕜 := ℝ) (p := x.2)).comp x hasFDerivAt_snd
  have h := (hr.mul ha.sin).neg.prodMk ((hr.mul ha.cos).prodMk
    (hasFDerivAt_const (0 : ℝ) x))
  unfold pa
  erw [h.fderiv]
  ext <;> simp [ea,pr]

theorem pol_rr (hu : ContDiffAt ℝ ∞ u (pol x)) :
    δ₂ er er (u ∘ pol) x = δ₂ (pr x) (pr x) u (pol x) := by
  rw [second_comp hu pol_reg.contDiffAt]
  simp only [pol_r,pr_diff,map_zero,add_zero]

theorem pol_aa (hu : ContDiffAt ℝ ∞ u (pol x)) :
    δ₂ ea ea (u ∘ pol) x = δ₂ (pa x) (pa x) u (pol x) -
      x.1*δ er (u ∘ pol) x := by
  rw [second_comp hu pol_reg.contDiffAt,δ,fderiv_comp _ (hu.differentiableAt (by simp))
    (pol_reg.differentiable (by simp) _)]
  simp only [pol_a,pa_diff,map_smul,smul_eq_mul,ContinuousLinearMap.comp_apply,pol_r]
  ring

end Layers

end RobustWave
