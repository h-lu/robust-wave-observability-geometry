module

public import Solution.CenterJets
public import Solution.UnitDirections

/-! Comparison of coordinate norms with the physical metric and of coordinate displacement with initial velocity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p : X} {x y u v w : Vec d} {s t : ℝ}


variable [IsManifold (Iₑ d) ∞ X] in
theorem local_lower (hB : Admissible B) (hx : x ∈ (chartAt (Vec d) p).target) :
    ∃ K > (0:ℝ), ∀ᶠ y in 𝓝 x, ∀ v : Vec d, ‖v‖^2 ≤ K * gForm B p y v v := by
  have hc : Continuous (fun v ↦ gForm B p x v v) :=
    (continuous_const.clm_apply continuous_id).clm_apply continuous_id
  obtain ⟨c,hc,hg⟩ := (isCompact_sphere (0:Vec d) 1).exists_forall_le'
    hc.continuousOn (a:=(0:ℝ)) (fun v hv ↦ gForm_pos B hx (by rintro rfl; simp at hv))
  have ht : ∀ᶠ y in 𝓝 x, ∀ w ∈ sphere (0:Vec d) 1, c/2 < gForm B p y w w := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro w hw
    exact (hB.form_cont continuousAt_fst hx continuousAt_snd continuousAt_snd
      (a:=(x,w))).eventually (lt_mem_nhds ((half_lt_self hc).trans_le (hg w hw)))
  refine ⟨(c/2)⁻¹,by positivity, ht.mono fun y hy v ↦ ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hv' := norm_pos_iff.mpr hv
  have he := hy (‖v‖⁻¹ • v) (by simp [norm_smul,hv'.ne'])
  rw [map_smul (gForm B p y),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,←mul_assoc,
    ←sq,inv_pow,inv_mul_eq_div,lt_div_iff₀ (by positivity)] at he
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]
  exact he.le

namespace Flight
variable {A : Flight B p x} {a c : Phase d} {z : View d}



theorem Prepared.chord (h : A.Prepared y) :
    ∃ K > (0:ℝ), ∀ᶠ a in 𝓝 (y,y), ‖a.2-a.1‖ ≤ K * ‖A.startV a‖ := by
  obtain ⟨K,s,hs,hk⟩ := (A.end_reg.contDiffAt.of_le (m:=1) (by simp)
    (x:=(y,0))).exists_lipschitzOnWith
  have ht : Tendsto (fun a : Phase d ↦ (a.1,(0:Vec d))) (𝓝 (y,y)) (𝓝 (y,0)) :=
    continuousAt_fst.prodMk_nhds continuousAt_const
  refine ⟨(K:ℝ)+1,by positivity,?_⟩
  filter_upwards [h.tend.eventually hs,ht.eventually hs,h.2.2,ht.eventually h.1.near]
    with a ha hb hc hd
  have he := hk.norm_sub_le ha hb
  rw [hc.eq,Good.diagonal hd] at he
  have h₁ : ‖a-(a.1,a.1)‖ = ‖a.2-a.1‖ := by simp [Prod.norm_def]
  have h₂ : ‖A.aim a-(a.1,(0:Vec d))‖ = ‖A.startV a‖ := by simp [Prod.norm_def,hc.fst,startV]
  rw [h₁,h₂] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end Flight

end Rays

end RobustWave
