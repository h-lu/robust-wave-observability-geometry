module

public import Solution.BlockEstimates

/-! Orthogonal unit directions and elementary quadratic identities in the actual coordinate metric. -/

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


theorem kernel_direction (l : Vec d →L[ℝ] ℝ) (hd : 2 ≤ d) :
    ∃ v, v ≠ 0 ∧ l v = 0 := by
  by_contra! h
  have hr : Function.Injective l.toLinearMap :=
    (injective_iff_map_eq_zero _).mpr (fun v hv ↦ by_contra fun hn ↦ h v hn hv)
  have he := LinearMap.finrank_le_finrank_of_injective hr
  simp [Vec] at he
  omega

theorem sub_component {g : TwoForm (Vec d)} {n v : Vec d}
    (hn : g n n = 1) (hv : g v v = 1) (he : g n v = g v n) :
    g n (v - g n v • n) = 0 ∧ g (v - g n v • n) (v - g n v • n) = 1 - g n v ^ 2 := by
  simp only [map_sub,map_smul,sub_apply,smul_apply,hn,hv,smul_eq_mul,←he]
  constructor <;> ring

theorem add_component {g : TwoForm (Vec d)} {n v : Vec d}
    (hn : g n n = 1) (hv : g v v = 1) (he : g n v = 0) (he' : g v n = 0)
    (a b : ℝ) :
    g n (a • n + b • v) = a ∧ g (a • n + b • v) (a • n + b • v) = a^2 + b^2 := by
  simp only [map_add,map_smul,add_apply,smul_apply,hn,hv,smul_eq_mul,he,he']
  constructor <;> ring

variable [IsManifold (Iₑ d) ∞ X]

theorem orthogonal_unit (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (n : Vec d) : ∃ v, gForm B p y v v = 1 ∧ gForm B p y n v = 0 := by
  obtain ⟨v,hv,he⟩ := kernel_direction (gForm B p y n) hB.1
  exact ⟨toUnit B p y v,toUnit_unit B hy hv,by simp [toUnit,he]⟩

theorem aligned_unit (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    {n v : Vec d} (he : gForm B p y n v = 0) :
    ∃ w, gForm B p y w w = 1 ∧ gForm B p y n w = 0 ∧
      gForm B p y v w = Real.sqrt (gForm B p y v v) := by
  by_cases hv : v = 0
  · obtain ⟨w,hw,hn⟩ := orthogonal_unit hB hy n
    exact ⟨w,hw,hn,by simp [hv]⟩
  have hp := gForm_pos B hy hv
  refine ⟨toUnit B p y v,toUnit_unit B hy hv,by simp [toUnit,he],?_⟩
  rw [toUnit,map_smul,smul_eq_mul,inv_mul_eq_div,div_eq_iff (Real.sqrt_pos.mpr hp).ne',
    Real.mul_self_sqrt hp.le]

end Rays

end RobustWave
