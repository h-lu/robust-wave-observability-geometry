module

public import Solution.SlopePolygon
public import Solution.ThinScale

/-! At the selected contact the linear and quadratic terms approximate the function in every direction, with a uniform remainder. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Sums

open Metric Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {x : E} {f : E → ℝ} {g : E → E →L[ℝ] ℝ}
    {L : E →L[ℝ] E →L[ℝ] ℝ} {p q : E →L[ℝ] ℝ} {r C : ℝ}


variable {ι : Type*} {l : Filter ι} {t : ι → ℝ} {a b : ι → E} {v w : E}

structure Expansion (f : E → ℝ) (p : E →L[ℝ] ℝ) (x : E) (L : E →L[ℝ] E →L[ℝ] ℝ) :
    Prop where
  ray : ∀ v : E, Tendsto (fun t ↦ Remainder f p x L t v) (𝓝[>] 0) (𝓝 0)
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 (0:E),
    |f (x+h) - f x - p h - L h h/2| ≤ ε * ‖h‖^2

theorem Touched.limit (h : Touched f g S C) (hx : x ∈ S) (hs : FullDirections S x)
    (hd : HasFDerivWithinAt g L S x) (ht : Tendsto t l (𝓝[>] 0))
    (ha : Tendsto a l (𝓝 v)) :
    Tendsto (fun i ↦ Remainder f (g x) x L (t i) (a i)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨n,hn,hc⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat (stepCost L C v)).eventually (gt_mem_nhds he))).exists
  obtain ⟨b,hb,hh⟩ := polygon h hx hs hd ht ha hn
  filter_upwards [hh,hb.eventually (gt_mem_nhds hc)] with i hi ht'
  rw [Real.dist_eq,sub_zero]
  exact hi.trans_lt ht'

theorem Touched.expansion [FiniteDimensional ℝ E] (h : Touched f g S C)
    (hx : x ∈ S) (hs : FullDirections S x) (hd : HasFDerivWithinAt g L S x) :
    Expansion f (g x) x L := by
  refine ⟨fun v ↦ h.limit hx hs hd tendsto_id tendsto_const_nhds,?_⟩
  intro ε he
  apply Packet.all_ultra
  intro u hu
  have ht : Tendsto (fun y : E ↦ ‖y‖) u (𝓝 0) :=
    (continuous_norm.tendsto 0 |>.mono_left hu).trans (by simp)
  rcases u.em (fun y ↦ y = 0) with hr|hr
  · filter_upwards [hr] with y hy
    simp [hy]
  have hp : Tendsto (fun y : E ↦ ‖y‖) u (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,hr.mono fun _ hh ↦ norm_pos_iff.mpr hh⟩
  let a := fun y : E ↦ ‖y‖⁻¹ • y
  have hA : ∀ᶠ y in u, a y ∈ sphere 0 1 := by
    filter_upwards [hr] with y hy
    simp [a,norm_smul,hy]
  have hc : (u.map a : Ultrafilter E).toFilter ≤ 𝓟 (sphere 0 1) := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact hA
  obtain ⟨v,_,hv⟩ := isCompact_iff_ultrafilter_le_nhds.mp (isCompact_sphere _ _) _ hc
  rw [Ultrafilter.coe_map] at hv
  have hl := h.limit hx hs hd hp (show Tendsto a u (𝓝 v) from hv)
  filter_upwards [hr,Metric.tendsto_nhds.mp hl ε he] with y hy he'
  have hh := norm_pos_iff.mpr hy
  rw [Real.dist_eq,sub_zero,Remainder,show ‖y‖ • a y = y from smul_inv_smul₀ hh.ne' y] at he'
  have heq : (f (x+y)-f x-‖y‖*g x (a y))/‖y‖^2 - L (a y) (a y)/2 =
      (f (x+y)-f x-g x y-L y y/2)/‖y‖^2 := by
    simp only [a,map_smul,smul_apply,smul_eq_mul]
    field_simp
  rw [heq,abs_div,abs_of_pos (pow_pos hh 2),div_lt_iff₀ (by positivity)] at he'
  exact he'.le

end Sums

end RobustWave
