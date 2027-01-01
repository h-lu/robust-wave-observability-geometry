module

public import Solution.Piola
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.HalfSpace
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Divergence in a chart without boundary and in the half-space pointing inward in coordinate zero. Convert the pinned cubical formulas with the exact Lebesgue normalization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {m d : ℕ}

def wallIn (m : ℕ) : Vec m →L[ℝ] Vec (m+1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 (Fin.cons 0 z.ofLp)
      map_add' := by
        intro x y
        ext i
        cases i using Fin.cases <;> simp
      map_smul' := by
        intro r x
        ext i
        cases i using Fin.cases <;> simp }

@[simp] theorem wallIn_zero (x : Vec m) : wallIn m x 0 = 0 := by simp [wallIn]
@[simp] theorem wallIn_succ (x : Vec m) (i : Fin m) : wallIn m x i.succ = x i :=
  by simp [wallIn]
theorem wallIn_inj (m : ℕ) : Function.Injective (wallIn m) := by
  intro v w h
  ext i
  rw [← wallIn_succ v i,h,wallIn_succ]

theorem wallIn_axis (j : Fin m) : wallIn m (axis j) = axis j.succ := by
  ext i
  cases i using Fin.cases <;> simp [axis]

def half (m : ℕ) : Set (Vec (m+1)) := {x | 0 < x 0}

theorem half_open (m : ℕ) : IsOpen (half m) :=
  isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (m+1)) : Vec (m+1) →L[ℝ] ℝ).continuous

def plain (d : ℕ) : Vec d ≃L[ℝ] (Fin d → ℝ) := PiLp.continuousLinearEquiv 2 ℝ _

def plainField (Y : Vec d → Vec d) : (Fin d → ℝ) → (Fin d → ℝ) :=
  plain d ∘ Y ∘ (plain d).symm

theorem plainField_reg {Y : Vec d → Vec d} (hY : ContDiff ℝ 1 Y) :
    ContDiff ℝ 1 (plainField Y) :=
  (plain d).contDiff.comp (hY.comp (plain d).symm.contDiff)

theorem plainField_compact {Y : Vec d → Vec d} (hY : HasCompactSupport Y) :
    HasCompactSupport (plainField Y) :=
  (hY.comp_homeomorph (plain d).symm.toHomeomorph).comp_left (map_zero (plain d))

theorem plain_div {Y : Vec d → Vec d} (hY : ContDiff ℝ 1 Y) (x : Fin d → ℝ) :
    divCoord Y (WithLp.toLp 2 x) =
      ∑ i, fderiv ℝ (plainField Y) x (Pi.single i 1) i := by
  have h := (plain d).hasFDerivAt.comp x (((hY.differentiable one_ne_zero
    ((plain d).symm x)).hasFDerivAt).comp x (plain d).symm.hasFDerivAt)
  rw [plainField,h.fderiv]
  rfl

theorem embedLp (d : ℕ) :
    MeasurableEmbedding (WithLp.toLp 2 : (Fin d → ℝ) → Vec d) :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding

theorem divergence_full {Y : Vec (m+1) → Vec (m+1)} (hY : ContDiff ℝ 1 Y)
    (hc : HasCompactSupport Y) : ∫ x, divCoord Y x = 0 := by
  rw [← (PiLp.volume_preserving_toLp (Fin (m+1))).integral_comp (embedLp _)]
  simp_rw [plain_div hY]
  exact (integral_divergence_eq_zero (plainField_reg hY) (plainField_compact hc)).2

theorem coordinate_ne_ae (m : ℕ) : ∀ᵐ x : Fin (m+1) → ℝ, x 0 ≠ 0 := by
  let l : (Fin (m+1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  have hh : LinearMap.ker l ≠ ⊤ := by
    intro he
    have hx : (fun _ ↦ (1:ℝ)) ∈ LinearMap.ker l := he.symm ▸ Submodule.mem_top
    exact one_ne_zero (LinearMap.mem_ker.mp hx)
  apply ae_iff.mpr
  simp only [not_not]
  exact (volume : Measure (Fin (m+1) → ℝ)).addHaar_submodule _ hh

theorem divergence_half {Y : Vec (m+1) → Vec (m+1)} (hY : ContDiff ℝ 1 Y)
    (hc : HasCompactSupport Y) :
    ∫ x in half m, divCoord Y x = -(∫ x, Y (wallIn m x) 0) := by
  rw [← (PiLp.volume_preserving_toLp (Fin (m+1))).setIntegral_preimage_emb (embedLp _),
    ← (PiLp.volume_preserving_toLp (Fin m)).integral_comp (embedLp _)]
  let H := {x : Fin (m+1) → ℝ | 0 ≤ x 0}
  have h : WithLp.toLp 2 ⁻¹' half m =ᵐ[volume] H := by
    filter_upwards [coordinate_ne_ae m] with x hx
    change 0 < x 0 ↔ 0 ≤ x 0
    exact (lt_iff_le_and_ne.trans (and_iff_left (Ne.symm hx)))
  rw [setIntegral_congr_set h]
  have he := (plainField_reg hY).contDiffOn.integral_divergence_coordinate_halfSpace
    (plainField_compact hc)
  refine Eq.trans (integral_congr_ae ?_) he.2.2
  filter_upwards [ae_restrict_mem (show MeasurableSet H from
    (isClosed_le continuous_const (continuous_apply 0)).measurableSet),
    ae_restrict_of_ae (coordinate_ne_ae m)] with x hx hn
  have h₁ : 0 < x 0 := lt_of_le_of_ne hx (Ne.symm hn)
  have hH : H ∈ 𝓝 x := ((continuous_apply 0).continuousAt).preimage_mem_nhds
    (Ici_mem_nhds h₁)
  rw [plain_div hY,fderivWithin_of_mem_nhds hH]

end RobustWave
