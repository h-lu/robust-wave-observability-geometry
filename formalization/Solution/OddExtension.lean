module

public import Solution.NormalSplit

/-! Odd reflection after the change from Euclidean to product coordinates. Both first order zero boundary values and the actual reflected representative are retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

open TauCeti TopologicalSpace
variable {m : ℕ}
local notation "V" => Vec (m+1)
local notation "N" => WithLp 2 (ℝ × Vec m)
local notation "H" => normalHalfSpace (E := Vec m) 0


variable {u : W1p0 volume (upper m) 2} {W : Wkp volume (upper m) 2 2}

theorem product_parity {w v f : N → ℝ}
    (hw : w =ᵐ[volume] (fun x ↦ (H : Set N).indicator v x -
      (H : Set N).indicator v (normalReflection (Vec m) 0 x)))
    (hv : v =ᵐ[volume.restrict H] f) :
    ∀ᵐ x ∂volume.restrict H, w x = f x ∧ w (normalLinearReflection (Vec m) x) = -f x := by
  let R := normalLinearReflection (Vec m)
  filter_upwards [ae_restrict_mem (H).isOpen.measurableSet, hv, ae_restrict_of_ae hw,
    ae_restrict_of_ae (R.measurePreserving.quasiMeasurePreserving.ae hw)] with x hx hxv hp hq
  have hn : R x ∉ H := by
    rw [mem_normalHalfSpace]
    change ¬ 0 < (normalLinearReflection (Vec m) x).fst
    have hx := (mem_normalHalfSpace _ _).mp hx
    simp [normalLinearReflection_apply,hx.le]
  unfold R at hn hq
  rw [hp,hq,normalLinear_zero,normalLinear_zero,
    normalLinearReflection_normalLinearReflection,indicator_of_mem hx,
    indicator_of_notMem hn,hxv,sub_zero,zero_sub]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 650000 in
theorem product_extension (h : Wkp.lowerOrder 1 W = u.val) :
    ∃ w : Wkp (volume : Measure N) ⊤ 2 2,
      ∀ᵐ x ∂volume.restrict H, Wkp.value 2 w x = W1p.value u.val (normalJoin m x) ∧
        Wkp.value 2 w (normalLinearReflection (Vec m) x) = -W1p.value u.val (normalJoin m x) := by
  let e := normalJoin m
  have he := e.measurePreserving
  have he' := normalJoin_pre m
  let U := Wkp.compLinearIsometryEquiv he he' 2 W
  have hu : Wkp.firstOrder 1 U ∈ w1p0Submodule volume H 2 := by
    rw [Wkp.firstOrder_one,← wkp0Submodule_one]
    unfold U
    rw [Wkp.lowerOrder_compLinearIsometryEquiv,h]
    apply Wkp.compLinearIsometryEquiv_mem_wkp0Submodule
    rw [wkp0Submodule_one]
    exact u.property
  obtain ⟨w,hw,_⟩ := Wkp.exists_value_ae_eq_sub_comp_normalReflection U hu
  refine ⟨w,?_⟩
  have hv : Wkp.value 2 U =ᵐ[volume.restrict H]
      fun x ↦ W1p.value u.val (e x) := by
    have hval := Wkp.value_compLinearIsometryEquiv_ae he he' 2 W
    rw [← Wkp.value_firstOrder 1 W,Wkp.firstOrder_one,h] at hval
    exact hval
  exact product_parity hw hv

end RobustWave
