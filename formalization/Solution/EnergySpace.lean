module

public import Solution.CoreDensity

/-! The genuine Hilbert completion and its canonical injective contraction with dense range in L². No spectral or elliptic regularity hypothesis enters this embedding. -/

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
variable [IsManifold (Iₑ d) ∞ X]

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {hB : Admissible B} {u v w : X → Vec n}


open UniformSpace

abbrev H₀ (hB : Admissible B) (n : ℕ) := Completion (Core hB n)

namespace Core

def embed (hB : Admissible B) (n : ℕ) : Core hB n →ₗᵢ[ℝ] H₀ hB n :=
  Completion.toComplₗᵢ

theorem dense_embed (hB : Admissible B) (n : ℕ) : DenseRange (embed hB n) :=
  Completion.denseRange_coe

theorem ind {P : H₀ hB n → Prop} (x : H₀ hB n) (hc : IsClosed {y | P y})
    (h : ∀ u : Core hB n, P (embed hB n u)) : P x := (dense_embed hB n).induction_on x hc h

variable [CompleteSpace E]

def lift (f : Core hB n →L[ℝ] E) : H₀ hB n →L[ℝ] E :=
  f.extend (embed hB n).toContinuousLinearMap

@[simp] theorem lift_apply (f : Core hB n →L[ℝ] E) (u : Core hB n) :
    lift f (embed hB n u) = f u :=
  f.extend_eq (e := (embed hB n).toContinuousLinearMap) (dense_embed hB n)
    (Completion.isUniformInducing_coe _) u

theorem lift_le (f : Core hB n →L[ℝ] E) {c : ℝ} (hf : ∀ u, ‖f u‖ ≤ c * ‖u‖) (u : H₀ hB n) :
    ‖lift f u‖ ≤ c * ‖u‖ := by
  refine ind u (isClosed_le (lift f).continuous.norm
    (continuous_const.mul continuous_id.norm)) fun v ↦ ?_
  rw [Pi.mul_apply,id_eq,lift_apply,LinearIsometry.norm_map]
  exact hf v

theorem valL_le (u : Core hB n) : ‖valL hB n u‖ ≤ ‖u‖ := by
  rw [valL_norm,norm_eq]
  exact h1_dom_l2 _ _

def clm (hB : Admissible B) (n : ℕ) : Core hB n →L[ℝ] Lp (Vec n) 2 B.vol :=
  (valL hB n).mkContinuous 1 fun u ↦ by rw [one_mul]; exact valL_le u

end Core

namespace H₀
open Core

def value (hB : Admissible B) (n : ℕ) : H₀ hB n →L[ℝ] Lp (Vec n) 2 B.vol :=
  lift (clm hB n)

@[simp] theorem value_embed (u : Core hB n) :
    value hB n (embed hB n u) = valL hB n u :=
  lift_apply _ _

theorem value_le (u : H₀ hB n) : ‖value hB n u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using! lift_le (clm hB n) (c := 1)
    (fun w ↦ by rw [one_mul]; exact valL_le w) u

theorem dense_value (hB : Admissible B) (n : ℕ) : DenseRange (value hB n) := by
  refine Dense.mono ?_ (dense_valL hB n)
  rintro _ ⟨u,rfl⟩
  exact ⟨embed hB n u,value_embed u⟩

theorem inner_embed (u : H₀ hB n) (v : Core hB n) :
    ⟪u,embed hB n v⟫ = ⟪value hB n u, v.shifted⟫ := by
  refine ind u (isClosed_eq (continuous_id.inner (𝕜 := ℝ) continuous_const)
    ((value hB n).continuous.inner (𝕜 := ℝ) continuous_const)) fun w ↦ ?_
  rw [value_embed,id_eq,LinearIsometry.inner_map_map]
  exact inner_def _ _

theorem value_injective (hB : Admissible B) (n : ℕ) : Function.Injective (value hB n) := by
  intro u v huv
  refine ext_inner_right ℝ fun w ↦ ?_
  refine ind w (isClosed_eq (continuous_const.inner (𝕜 := ℝ) continuous_id)
    (continuous_const.inner (𝕜 := ℝ) continuous_id)) fun f ↦ ?_
  rw [id_eq,inner_embed,inner_embed,huv]

end H₀

end RobustWave
