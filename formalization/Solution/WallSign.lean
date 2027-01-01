module

public import Solution.FlexibleField
public import Solution.LocalTest

/-! Stable outward sign of a linear test in the same coordinates as the two closed sets. -/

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
variable {z : Site d} {j : Joint d} {l : Cov d} {q : Jet d}
  {a : Data d} {ρ : Vec d → ℝ} {b C : ℝ} {S F : Set (ℝ × X)}
  {U V : Set (Site d)} {H : TwoForm (Site d)} {G : TwoForm (Joint d)}


def Outward (B : Body d X) (p : X) (x : Vec d) (l : Cov d) :=
  (chartAt (Vec d) p).symm x ∈ frontier B.D →
    ∃ ρ, Boundary B p ρ x ∧ 0 < l (0,unitOut B p ρ x)

theorem Boundary.near_wall (h : Boundary B p ρ x) (hB : Admissible B) :
    ∀ᶠ y in 𝓝 x, (chartAt (Vec d) p).symm y ∈ frontier B.D → Boundary B p ρ y := by
  let C := chartAt (Vec d) p
  filter_upwards [h.near,h.2.2.2.2.eventually_nhds,C.open_target.eventually_mem h.1]
    with y hy he hc
  intro hm
  have hh := hm.1
  rw [←hB.2.2.2.1,closure_closure,hB.2.2.2.1] at hh
  refine hy (le_antisymm (he.self_of_nhds.mp hh) ?_)
  by_contra! hn
  apply hm.2
  apply mem_interior_iff_mem_nhds.mpr
  have ht := (C.continuousAt (C.map_target hc)).tendsto
  rw [C.right_inv hc] at ht
  filter_upwards [ht.eventually he,ht.eventually (h.2.1.continuous.continuousAt.eventually
    (gt_mem_nhds hn)),C.open_source.eventually_mem (C.map_target hc)] with r hr hr' hs
  have ht' : C.symm (C r) ∈ B.D := hr.mpr hr'.le
  rwa [C.left_inv hs] at ht'

variable [IsManifold (Iₑ d) ∞ X]

theorem Outward.near (h : Outward B p x l) (hB : Admissible B)
    (hx : x ∈ (chartAt (Vec d) p).target) :
    ∀ᶠ a in 𝓝 (x,l), Outward B p a.1 a.2 := by
  by_cases ht : (chartAt (Vec d) p).symm x ∈ frontier B.D
  · obtain ⟨ρ,hρ,hp⟩ := h ht
    have hn := (hB.unit_reg hx hρ.2.1.contDiffAt hρ.2.2.2.1).continuousAt
    have he : ContinuousAt (fun a : Data d ↦ a.2 (0,unitOut B p ρ a.1)) (x,l) :=
      continuousAt_snd.clm_apply (continuousAt_const.prodMk_nhds
        (hn.tendsto.comp continuousAt_fst.tendsto))
    filter_upwards [continuousAt_fst.eventually (hρ.near_wall hB),he.eventually (lt_mem_nhds hp)]
      with a ha ha'
    exact fun hw ↦ ⟨ρ,ha hw,ha'⟩
  have he := ((chartAt (Vec d) p).symm.continuousAt hx).eventually
    (isClosed_frontier.isOpen_compl.eventually_mem ht)
  exact (continuousAt_fst.eventually he).mono fun _ hh hw ↦ (hh hw).elim

theorem Boundary.outward (h : Boundary B p ρ x)
    (hl : 0 < l (0,sharp B p x (fderiv ℝ ρ x))) : Outward B p x l := by
  intro _
  refine ⟨ρ,h,?_⟩
  rw [unitOut,show ∀ t : ℝ, ((0:ℝ),t • chartGrad B p ρ x) = t • ((0:ℝ),chartGrad B p ρ x)
    from fun _ ↦ by simp,map_smul,smul_eq_mul]
  exact mul_pos (inv_pos.mpr (normalScale_pos B h.1 h.2.2.2.1)) hl

end Rays

end RobustWave
