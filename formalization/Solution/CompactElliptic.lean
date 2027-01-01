module

public import Solution.GradientChange
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! A uniformly elliptic extension by smooth interpolation with the identity. Constants are chosen from compact sets of positions and unit vectors. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

open scoped Matrix NNReal
open TauCeti.PDE
variable {d : ℕ} {S U : Set (Vec d)}
  {a : Vec d → Matrix (Fin d) (Fin d) ℝ}
local notation "V" => Vec d

set_option synthInstance.maxHeartbeats 120000 in
theorem elliptic_compact (hc : IsCompact S)
    (ha : ContinuousOn (fun x ↦ matrixBilinearForm (a x)) S)
    (hp : ∀ x ∈ S, ∀ ξ : V, ξ ≠ 0 → 0 < matrixBilinearForm (a x) ξ ξ) :
    ∃ l L : ℝ, l ≤ 1 ∧ 1 ≤ L ∧ UniformlyEllipticOn S a l L := by
  let F := fun x : V × V ↦ matrixBilinearForm (a x.1) x.2 x.2
  have hf : ContinuousOn F (S ×ˢ Metric.sphere 0 1) :=
    ((ha.comp continuousOn_fst (show MapsTo Prod.fst (S ×ˢ Metric.sphere (0 : V) 1) S from fun _ hx ↦ hx.1)).clm_apply continuousOn_snd).clm_apply
      continuousOn_snd
  have hpos (x) (hx : x ∈ S ×ˢ Metric.sphere (0 : V) 1) : 0 < F x := by
    apply hp _ hx.1
    exact ne_of_mem_of_not_mem hx.2 (by simp)
  obtain ⟨l,hl,hb⟩ := (hc.prod (isCompact_sphere _ _)).exists_forall_le' hf hpos
  obtain ⟨L,hL⟩ := hc.exists_bound_of_continuousOn
    (f := fun x ↦ matrixBilinearForm (a x)) ha
  refine ⟨min l 1,max L 1,min_le_right _ _,le_max_right _ _,uniformlyEllipticOn_iff.mpr ⟨lt_min hl one_pos,
    (min_le_right _ _).trans (le_max_right _ _),fun x hx ↦ ⟨fun ξ ↦ ?_,fun η ξ ↦ ?_⟩⟩⟩
  · rw [← matrixBilinearForm_self]
    by_cases hξ : ξ = 0
    · simp [hξ]
    have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hv : ‖ξ‖⁻¹ • ξ ∈ Metric.sphere (0 : V) 1 := by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
    have h := hb (x,‖ξ‖⁻¹ • ξ) ⟨hx,hv⟩
    simp only [F,map_smul,smul_apply,smul_eq_mul] at h
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans ?_
    field_simp at h
    linarith
  · rw [← matrixBilinearForm_apply,← Real.norm_eq_abs]
    exact ((matrixBilinearForm (a x)).le_opNorm₂ η ξ).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((hL x hx).trans (le_max_left _ _)) (norm_nonneg _))
          (norm_nonneg _))

set_option synthInstance.maxHeartbeats 120000 in
theorem matrix_lipschitz (ha : ∀ i j, ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ a x i j)) :
    ∃ K, LipschitzWith K (fun x ↦ matrixBilinearForm (a x)) := by
  choose K hK using ha
  refine ⟨∑ i, ∑ j, K i j,LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm,← matrixBilinearForm_sub]
  refine (norm_matrixBilinearForm_le_sum_abs _).trans ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Matrix.sub_apply,← Real.dist_eq]
  exact (hK i j).dist_le_mul x y

end RobustWave
