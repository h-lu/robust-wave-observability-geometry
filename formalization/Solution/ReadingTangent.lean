module

public import Solution.ReadingGerm
public import Mathlib.Analysis.Calculus.LagrangeMultipliers

/-! Restriction to tangential rows depends only on the germ of a finite-regularity trace. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ}
local notation "V" => Vec d
local notation "I" => Fin d
local notation "e" => @axis d
variable {f g r a b w : Vec d → ℝ} {x y z u v : Vec d}


local notation "C2" => ContDiffAt ℝ 2
local notation "C1" => ContDiffAt ℝ 1
variable {m : ℕ} {L : Directions d m}

def Same (r : V → ℝ) (x : V) (f g : V → ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, r y = 0 → f y = g y

structure Tangent (r : V → ℝ) (x : V) (L : Directions d m) : Prop where
  reg : Sm r
  edge : r x = 0
  unit : fderiv ℝ r x ≠ 0
  flat : ∀ᶠ y in 𝓝 x, r y = 0 → ∀ i, L.act i r y = 0

theorem Tangent.near (h : Tangent r x L) :
    ∀ᶠ y in 𝓝 x, r y = 0 → Tangent r y L := by
  filter_upwards [h.flat.eventually_nhds,
    (h.reg.continuous_fderiv (by simp)).continuousAt.eventually_ne h.unit] with y hy he hr
  exact ⟨h.reg,hr,he,hy⟩

theorem Directions.reg1 (h : C2 f x) (L : Directions d m) (i) : C1 (L.act i f) x :=
  (h.fderiv_right (by norm_num)).clm_apply ((L.reg i).contDiffAt.of_le (by simp))

theorem Same.deriv (h : Same r x f g) (ht : Tangent r x L)
    (hf : C1 f x) (hg : C1 g x) (i) : L.act i f x = L.act i g x := by
  have he : IsLocalExtrOn (f-g) {y | r y = r x} x := by
    right
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds h] with y hy he
    simp [he ((show r y = r x from hy).trans ht.edge),h.self_of_nhds ht.edge]
  have h₁ := ht.reg.contDiffAt (x:=x)
  have h₂ : C1 (f-g) x := hf.sub hg
  obtain ⟨k,l,hn,hh⟩ := he.exists_multipliers_of_hasStrictFDerivAt_1d
    (h₁.hasStrictFDerivAt (h₁.differentiableAt (by simp)).hasFDerivAt (by simp))
    (h₂.hasStrictFDerivAt (h₂.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero)
  have hl : l ≠ 0 := by
    intro h0
    rw [h0,zero_smul,add_zero] at hh
    exact hn (Prod.ext ((smul_eq_zero.mp hh).resolve_right ht.unit) h0)
  have hx := DFunLike.congr_fun hh (L.D i x)
  have hz : fderiv ℝ r x (L.D i x) = 0 := ht.flat.self_of_nhds ht.edge i
  rw [add_apply,smul_apply,smul_eq_mul,hz,mul_zero,zero_add,smul_apply,smul_eq_mul,
    fderiv_sub (hf.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero),sub_apply,
    zero_apply] at hx
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hl)

theorem Same.short (h : Same r x f g) (ht : Tangent r x L)
    (hf : C1 f x) (hg : C1 g x) : L.short f x = L.short g x :=
  Prod.ext (h.self_of_nhds ht.edge) (funext fun i ↦ h.deriv ht hf hg i)

theorem Same.long (h : Same r x f g) (ht : Tangent r x L)
    (hf : C2 f x) (hg : C2 g x) : L.long f x = L.long g x := by
  apply Prod.ext (h.short ht (hf.of_le (by norm_num)) (hg.of_le (by norm_num)))
  have hh (i j) : L.act i (L.act j f) x = L.act i (L.act j g) x := by
    apply Same.deriv _ ht (L.reg1 hf _) (L.reg1 hg _)
    filter_upwards [h.eventually_nhds,ht.near,hf.eventually (by simp),hg.eventually (by simp)]
      with y he h' h₁ h₂ hy
    exact Same.deriv he (h' hy) (h₁.of_le (by norm_num)) (h₂.of_le (by norm_num)) j
  apply funext
  apply Sym2.ind
  intro i j
  simp only [Directions.long,Sym2.lift_mk,hh]

end Recovery

end RobustWave
