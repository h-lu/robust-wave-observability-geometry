module

public import Solution.SmoothEnergy

/-! The smooth shifted energy balance for a general right-hand side, and its relation with eNorm. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w v : ℝ × X → Vec n} {A : Potential X n} {φ : X → Vec n}

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

def shiftResidual (B : Body d X) (μ : ℝ) (w : ℝ × X → Vec n) (z : ℝ × X) :=
  dt (dt w) z - lap B (fun y ↦ w (z.1,y)) z.2 + μ^2 • w z

omit [SecondCountableTopology X] in
theorem Admissible.energy_eq (hB : Admissible B) (μ : ℝ)
    (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w) (t : ℝ) :
    smoothEnergy B μ w t = μ^2 * l2 B.vol (fun x ↦ w (t,x)) ^ 2 +
      l2 B.vol (fun x ↦ dt w (t,x)) ^ 2 + l2 B.vol (fun x ↦ gradLength B w (t,x)) ^ 2 := by
  have hc := (space_reg hw t).continuous
  have hd := (space_reg (dt_reg hw) t).continuous
  have hg := (hB.gradLength_continuous hw).comp ((continuous_const (y := t)).prodMk continuous_id)
  have hv := hB.volumeFacts
  have h₁ := hB.vol_int ((hc.norm.pow 2).continuousOn)
  have h₂ := hB.vol_int ((hd.norm.pow 2).continuousOn)
  have h₃ := hB.vol_int ((hg.norm.pow 2).continuousOn)
  rw [l2_sq (hv.memLp hc.continuousOn 2),l2_sq (hv.memLp hd.continuousOn 2)]
  erw [l2_sq (hv.memLp hg.continuousOn 2),← integral_const_mul,
    ← integral_add (h₁.const_mul _) h₂,← integral_add ((h₁.const_mul _).add h₂) h₃]
  apply integral_congr_ae
  filter_upwards with x
  simp only [energyDensity,jointPair,Function.comp_apply,gradLength,id_eq,Real.norm_eq_abs,
    Pi.add_apply,Pi.pow_apply,sq_abs,gradSize_sq B]

omit [SecondCountableTopology X] in
theorem Admissible.energy_one (hB : Admissible B)
    (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w) (t : ℝ) :
    smoothEnergy B 1 w t = eNorm B w (dt w) (gradLength B w) t ^ 2 := by
  rw [hB.energy_eq 1 hw,one_pow,one_mul,eNorm,Real.sq_sqrt (by positivity)]

theorem Admissible.energy_balance (hB : Admissible B) (μ : ℝ)
    (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (hz : ∀ t ∈ J b, ∀ x ∈ frontier B.D, w (t,x) = 0) (hb : 0 < b) (ht : t ∈ J b) :
    HasDerivAt (smoothEnergy B μ w)
      (∫ x, 2 * ⟪dt w (t,x),shiftResidual B μ w (t,x)⟫ ∂B.vol) t := by
  let u := fun x ↦ w (t,x)
  let p := fun x ↦ dt w (t,x)
  let a := fun x ↦ dt (dt w) (t,x)
  have hu : ContMDiff (Iₑ d) (Iₑ n) ∞ u := space_reg hw t
  have hp : Test B p := dt_test hw hz hb ht
  have ha : Continuous a := (space_reg (dt_reg (dt_reg hw)) t).continuous
  let G := fun x ↦ μ^2 * (2 * ⟪u x,p x⟫) + 2 * ⟪p x,a x⟫
  let H := fun x ↦ ⟪p x,lap B u x⟫
  have hi : Integrable G B.vol := hB.vol_int
    ((continuous_const.mul (continuous_const.mul (hu.continuous.inner (𝕜 := ℝ) hp.1.continuous))).add
      (continuous_const.mul (hp.1.continuous.inner (𝕜 := ℝ) ha))).continuousOn
  have hh : Integrable H B.vol :=
    hB.vol_int (hp.1.continuous.inner (hB.lap_smooth hu).continuous).continuousOn
  have hj := hB.vol_int (hB.gradPair_smooth hp.1 hu).continuous.continuousOn
  have he : (fun x ↦ 2 * ⟪dt w (t,x),shiftResidual B μ w (t,x)⟫) = fun x ↦ G x - 2 * H x := by
    ext x
    change 2 * ⟪p x,a x - lap B u x + μ^2 • u x⟫ = _
    unfold G H
    rw [inner_add_right,inner_sub_right,real_inner_smul_right,real_inner_comm (u x)]
    ring
  have hr : (∫ x, energyRate B μ w (t,x) ∂B.vol) =
      ∫ x, 2 * ⟪dt w (t,x),shiftResidual B μ w (t,x)⟫ ∂B.vol := by
    change (∫ x, G x + 2 * gradPair B p u x ∂B.vol) = _
    rw [he,integral_add hi (hj.const_mul _),integral_sub hi (hh.const_mul _),
      integral_const_mul,integral_const_mul]
    unfold H
    rw [hp.green hB hu]
    ring
  rw [← hr]
  exact hB.energy_deriv μ hw t

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem StrongEquation.shiftResidual_eq (hw : StrongEquation B b A w) (μ : ℝ)
    (ht : t ∈ J b) (hx : x ∈ interior B.D) :
    shiftResidual B μ w (t,x) = μ^2 • w (t,x) - A (t,x) (w (t,x)) := by
  simp only [shiftResidual,hw.eqn t ht x hx]
  abel

end RobustWave
