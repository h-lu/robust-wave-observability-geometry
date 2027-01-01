module

public import Solution.JetSize
public import Solution.SpatialRegular

/-! Second derivative estimate for a scalar function transported by a chart map. The Christoffel correction is included in the coefficient. -/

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

local notation "V" => Vec d
variable {a : Vec d → ℝ} {g : Vec d → Vec d}


def hessWeight (B : Body d X) (p : X) (g : V → V) (y v w : V) : ℝ :=
  ‖fderiv ℝ g y v‖ * ‖fderiv ℝ g y w‖ + ‖spaceHess B p y g v w‖

theorem spaceHess_comp (B : Body d X) (p : X)
    (ha : ContDiffAt ℝ 2 a (g y)) (hg : ContDiffAt ℝ 2 g y) (v w : V) :
    spaceHess B p y (a ∘ g) v w =
      fderiv ℝ (fderiv ℝ a) (g y) (fderiv ℝ g y v) (fderiv ℝ g y w) +
        fderiv ℝ a (g y) (spaceHess B p y g v w) := by
  rw [spaceHess,← c2_second (ha.comp y hg),c2_chain ha hg,c2_second ha,c2_second hg,
    fderiv_comp y (ha.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num)),
    ContinuousLinearMap.comp_apply,spaceHess,map_sub,add_sub_assoc]

theorem spaceHess_estimate (B : Body d X) (p : X)
    (ha : ContDiffAt ℝ 2 a (g y)) (hg : ContDiffAt ℝ 2 g y) (v w : V) :
    ‖spaceHess B p y (a ∘ g) v w‖ ≤ hessWeight B p g y v w * twoJetNorm a (g y) := by
  rw [spaceHess_comp B p ha hg,hessWeight,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [mul_comm _ (twoJetNorm _ _),← mul_assoc]
    refine ((fderiv ℝ (fderiv ℝ a) (g y) _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact ((fderiv ℝ (fderiv ℝ a) (g y)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (twoJetNorm_second _ _) (norm_nonneg _))
  rw [mul_comm _ (twoJetNorm _ _)]
  exact ((fderiv ℝ a (g y)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (twoJetNorm_first _ _) (norm_nonneg _))

variable [IsManifold (Iₑ d) ∞ X]

theorem hessWeight_cont (hB : Admissible B) (hy : y ∈ (chartAt V p).target)
    (hg : ContDiffAt ℝ ∞ g y) (v w : V) :
    ContinuousAt (fun z ↦ hessWeight B p g z v w) y := by
  have hd := hg.fderiv_right (m := ∞) (by simp)
  have hd' := hd.fderiv_right (m := ∞) (by simp)
  have h (v : V) := (hd.clm_apply (contDiffAt_const (c := v))).continuousAt.norm
  have hs := ((hd'.clm_apply (contDiffAt_const (c := v))).clm_apply
    (contDiffAt_const (c := w))).sub (hd.clm_apply (hB.gamma_reg hy v w))
  exact ((h v).mul (h w)).add hs.continuousAt.norm

end RobustWave
