module

public import Solution.TangentLift

/-! The projected rank criterion for any locally finite family with an arbitrary fixed background. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select

open Metric Real
open scoped NNReal
variable {d n : ℕ} {I J : Type*} {r s K L M : ℝ}
namespace Screen
variable (E : Vec n →ₗᵢ[ℝ] Vec d)


theorem extend {t : Finset I} {v : t → ℝ} (hv : v ∈ cube t) :
    ∃ u ∈ cube I, t.restrict u = v := by
  classical
  let u (i : I) := if h : i ∈ t then v ⟨i,h⟩ else 0
  refine ⟨u,in_cube.mpr (fun i ↦ ?_),?_⟩
  · unfold u
    split
    · exact in_cube.mp hv _
    · exact ⟨le_rfl,zero_le_one⟩
  funext i
  exact dite_eq_left i.property

variable {E} {C : Pencil d} {t : Finset I} {G : I → Jet n} {P : (I → ℝ) → Jet n}

theorem control (h : Matches E C (synth fun i : t ↦ G i) M s)
    (hk : 0 ≤ K) (hb : ∀ u ∈ cube I, ‖P u‖ ≤ K)
    (hp : ∀ u, P u = P 0 + ∑ i ∈ t, u i • G i)
    (hu : (t.card:ℝ) ≤ L) (hc : price K (charge d C.r * M) ≤ L) :
    Control L (fun u ↦ reading (P u)) := by
  let A := synth (fun i : t ↦ G i)
  let F := fun v ↦ P 0 + A v
  have he (u) : P u = F (t.restrict u) := by
    rw [hp u]; unfold F A
    exact congr_arg (P 0 + ·) (Finset.sum_coe_sort t (fun i ↦ u i • G i)).symm
  have hf : Continuous F := continuous_const.add A.continuous_of_finiteDimensional
  have hj (v) (hv : v ∈ cube t) : ‖F v‖ ≤ K := by
    obtain ⟨u,hu,rfl⟩ := extend hv
    rw [←he u]; exact hb u hu
  have ha (v w) : F v - F w = A (v-w) := by rw [map_sub]; unfold F; abel
  obtain ⟨D⟩ := h.approx
  obtain ⟨H⟩ := drive E D C.dim (mul_nonneg (charge_nonneg _ _) h.nonneg) hk hf hj ha
  exact ⟨t,hu,fun v ↦ reading (F v),fun u ↦ congr_arg reading (he u),H.relax hc⟩

theorem match_single (hl : C.l = 1) (hm : C.N = 0) (hM : 0 ≤ M) (hs : 0 ≤ s)
    (hc : charge d C.r * s ≤ 1/104)
    (hj : ∀ i, ∃ j ∈ t, ∃ a : ℝ, |a| ≤ M ∧ ‖a • G j - trim E (model C i)‖ ≤ s) :
    Matches E C (synth fun j : t ↦ G j) M s := by
  refine ⟨hl,hm,hM,hs,hc,fun i ↦ ?_⟩
  obtain ⟨j,hj,a,ha,hh⟩ := hj i
  refine ⟨a • G j,?_,hh⟩
  exact ((makes_one (fun k : t ↦ G k) ⟨j,hj⟩).smul a).relax (by rw [mul_one]; exact ha)

end Screen

end Select

end RobustWave
