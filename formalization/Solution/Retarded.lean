module

public import Solution.Conjugation
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Smooth causal primitive from a fixed left endpoint. The product chart integral is over the fixed real interval [0,1]. -/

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

variable {w v : ℝ × X → Vec n} {A : Potential X n}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
namespace Lorentz
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

open intervalIntegral

def timePrimitive (b : ℝ) (a : ℝ × X → ℝ) (z : ℝ × X) :=
  ∫ t in -b..z.1, a (t,z.2)

omit [MeasurableSpace X] in
theorem primitive_reg (ha : Reg d a) (b : ℝ) : Reg d (timePrimitive b a) := by
  intro z
  let p := z.2
  let c := chartAt (Vec d) p
  let S := (univ : Set ℝ) ×ˢ c.target
  have ho : IsOpen S := isOpen_univ.prod c.open_target
  let f := fun (q : ℝ × Vec d) (r : ℝ) ↦ localField (d := d) p a ((q.1+b)*r+(-b),q.2)
  have hf : ContDiffOn ℝ ∞ (Function.uncurry f) (S ×ˢ Icc 0 1) := by
    rintro ⟨q,r⟩ h
    let g := fun x : (ℝ × Vec d) × ℝ ↦ ((x.1.1+b)*x.2+(-b),x.1.2)
    have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
    have hq : (g (q,r)).2 ∈ (chartAt (Vec d) p).target := h.1.2
    exact ((local_regular hq (ha _)).comp (q,r) hg.contDiffAt).contDiffWithinAt
  have hi : ContDiffOn ℝ ∞ (fun q ↦ ∫ r in Ioc 0 1, f q r) S :=
    ContDiffOn.parametric_integral ho isCompact_Icc Ioc_subset_Icc_self hf
      (by simp)
  have he : localField (d := d) p (timePrimitive b a) =
      fun q ↦ (q.1+b) * ∫ r in Ioc 0 1, f q r := by
    funext q
    have hh := smul_integral_comp_mul_add (fun t ↦ a (t,c.symm q.2))
      (a := 0) (b := 1) (q.1+b) (-b)
    rw [integral_of_le zero_le_one,smul_eq_mul,mul_zero,zero_add,mul_one,add_neg_cancel_right] at hh
    exact hh.symm
  have hm : ContDiffAt ℝ ∞ (localField p (timePrimitive b a)) (coord (d := d) p z) := by
    rw [he]
    exact (contDiffAt_fst.add contDiffAt_const).mul (hi.contDiffAt (ho.mem_nhds
      ⟨mem_univ _,mem_chart_target _ _⟩))
  have hs : z.2 ∈ c.source := mem_chart_source _ _
  exact (coord_regular_comp hs hm).congr_of_eventuallyEq (decode_germ hs _).symm

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] in
theorem primitive_dt (ha : Reg d a) (b : ℝ) : dt (timePrimitive b a) = a := by
  funext z
  have hc := (time_reg ha z.2).continuous
  exact (integral_hasDerivAt_right (hc.intervalIntegrable (-b) z.1)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).deriv

def retarded (b l : ℝ) (a : ℝ × X → ℝ) :=
  (fun z : ℝ × X ↦ l * e (-l) z.1) * timePrimitive b ((fun z ↦ e l z.1) * a)

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] in
theorem time_exp_reg (l : ℝ) : Reg d (fun z : ℝ × X ↦ e l z.1) :=
  (contMDiff_iff_contDiff.mpr (e_reg l)).comp contMDiff_fst

omit [MeasurableSpace X] in
theorem retarded_reg (ha : Reg d a) (b l : ℝ) : Reg d (retarded b l a) :=
  (contMDiff_const.mul (time_exp_reg (-l))).mul (primitive_reg ((time_exp_reg l).mul ha) b)

omit [MeasurableSpace X] in
theorem retarded_dt (ha : Reg d a) (b l : ℝ) (z : ℝ × X) :
    dt (retarded b l a) z = l*(a z-retarded b l a z) := by
  have hf : Reg d (fun z : ℝ × X ↦ l * e (-l) z.1) := contMDiff_const.mul (time_exp_reg (-l))
  have hg := (time_exp_reg l).mul ha
  have he : dt (fun z : ℝ × X ↦ l*e (-l) z.1) z = l*(Real.exp ((-l)*z.1)*(-l)) :=
    by simpa only [mul_one] using! ((((hasDerivAt_id' z.1).const_mul (-l)).exp).const_mul l).deriv
  have he' : e (-l) z.1 * e l z.1 = 1 := by
    rw [e,e,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero]
  rw [retarded,dt_mul hf (primitive_reg hg b),primitive_dt hg b,he]
  simp only [Pi.mul_apply]
  change l*(e (-l) z.1*(-l))*_ + _ = _
  linear_combination l * a z * he'
end Lorentz

end RobustWave
