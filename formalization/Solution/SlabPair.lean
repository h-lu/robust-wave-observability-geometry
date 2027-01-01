module

public import Solution.TimeFTC
public import Solution.SliceExists

/-! Integration of L² spatial pairings on each closed prefix of the slab. The representative need only agree with a Bochner path at almost every time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {b t : ℝ} {n : ℕ}
    {w : ℝ × X → Vec n} {u v : X → Vec n} {U : ℝ → Lp (Vec n) 2 ν}
    {p q : Lp (Vec n) 2 ν} {A E : Type*} [MeasurableSpace A] {μ : Measure A}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)

theorem pair_L2 (hu : u =ᵐ[ν] p) (hv : v =ᵐ[ν] q) :
    (∫ x, ⟪u x,v x⟫ ∂ν) = ⟪p,q⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu,hv] with x hx hx'
  rw [hx,hx']

theorem integrable_L2_pair {f g : A → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun a ↦ ⟪f a,g a⟫) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with a ha ha'
  rw [ha,ha']

theorem integral_inner_left {f : A → E} [CompleteSpace E] (hf : Integrable f μ) (z : E) :
    (∫ a, ⟪f a,z⟫ ∂μ) = ⟪∫ a, f a ∂μ,z⟫ := by
  rw [real_inner_comm z _,← integral_inner hf]
  exact integral_congr_ae (.of_forall fun _ ↦ real_inner_comm _ _)

theorem prefix_measure_le (ht : t ∈ J b) :
    (volume : Measure ℝ).restrict (Icc (-b) t) ≤ 𝕞 :=
  Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl

theorem pair_prefix [SFinite ν] (ht : t ∈ J b)
    (h : Integrable (fun z ↦ ⟪w z,v z.2⟫) (slab ν b))
    (hU : Integrable U 𝕞)
    (he : ∀ᵐ r ∂𝕞, (fun x ↦ w (r,x)) =ᵐ[ν] U r) (hv : v =ᵐ[ν] q) :
    (∫ z in Icc (-b) t ×ˢ univ, ⟪w z,v z.2⟫ ∂((volume : Measure ℝ).prod ν)) =
      ⟪∫ r in Icc (-b) t, U r,q⟫ := by
  rw [prefix_integral ht h,← integral_inner_left (hU.mono_measure (prefix_measure_le ht))]
  exact integral_congr_ae ((he.filter_mono (ae_mono (prefix_measure_le ht))).mono
    fun _ hr ↦ pair_L2 hr hv)

end RobustWave
