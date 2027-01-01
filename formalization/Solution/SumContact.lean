module

public import Solution.SumPenalty

/-! Removing the tilt gives a second order Taylor expansion of the separable function with a joint upper bound. -/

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

variable {A R H Q : Bi E} {δ : ℝ}

theorem unbend (R : Bi E) (x h : E) :
    R (x+h) (x+h) - R x x = sym R x h + sym R h h/2 := by
  simp only [sym,add_apply,map_add,ContinuousLinearMap.flip_apply]
  ring

theorem unbend_expansion (h : Expansion (tilted S p A R) q x L) :
    Expansion (env S p A) (q + sym R x) x (L + sym R) := by
  constructor
  · intro v
    apply (h.ray v).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have he := unbend R x (t • v)
    simp only [smul_apply,map_smul,smul_eq_mul] at he
    simp only [Remainder,tilted,add_apply]
    field_simp
    linarith
  intro ε he
  filter_upwards [h.small ε he] with v hv
  apply le_trans _ hv
  simp only [tilted,add_apply]
  apply le_of_eq
  congr 1
  linarith [unbend R x v]

theorem Expansion.limit (h : Expansion f q x L) (v : E) :
    Tendsto (fun t : ℝ ↦ (f (x+t • v)-f x-t*q v)/t^2) (𝓝[>] 0) (𝓝 (L v v/2)) := by
  simpa [Remainder] using (h.ray v).add (tendsto_const_nhds (x:=L v v/2))

theorem Expansion.rect (h : Expansion f q x L) (u v : E)
    (he : ∀ t : ℝ, f (x+t • (u+v)) + f x = f (x+t • u) + f (x+t • v)) :
    L (u+v) (u+v) = L u u + L v v := by
  have ht : L (u+v) (u+v)/2 = L u u/2 + L v v/2 := by
    refine tendsto_nhds_unique (h.limit _) (((h.limit u).add (h.limit v)).congr ?_)
    intro t
    simp only [map_add,←add_div]
    congr 1
    linarith [he t]
  linarith

theorem Model.contact [FiniteDimensional ℝ E] (h : Model S p H Q δ) (hr : 0 < r) :
    ∃ x z q L, z ∈ S ∧ ‖z‖ ≤ 2*r ∧ ‖q‖ ≤ (1+‖sym (H+(2*δ) • Q)‖)*r ∧
      env S p (scale H δ • Q) x = entry p (scale H δ • Q) x z ∧
      Expansion (env S p (scale H δ • Q)) q x L ∧
      ∀ v, L v v/2 ≤ H v v + 2*δ*Q v v := by
  let R := H+(2*δ) • Q
  let A := scale H δ • Q
  have hc : Continuous (tilted S p A R) :=
    (env_reg h.compact p A).sub (by fun_prop)
  obtain ⟨x,q,L,hx,hq,ha,he,hl⟩ := near_max hc hr h.positive h.origin h.strict
    (add_nonneg (norm_nonneg A) (norm_nonneg R)) (tilted_lower h.compact h.zero p A R)
  obtain ⟨z,hz,hh⟩ := env_max h.compact h.zero p A x
  refine ⟨x,z,q+sym R x,L+sym R,hz,h.location hr hx hq ha hz hh,?_,hh,
    unbend_expansion he,?_⟩
  · rw [add_mul,one_mul]
    exact (norm_add_le ..).trans (add_le_add hq ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _))))
  intro v
  simp only [R,sym,add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.flip_apply]
  linarith [hl v]

end Sums

end RobustWave
