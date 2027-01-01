module

public import Solution.HessianBlocks

/-! The two diagonal block errors and the squared norm error of the mixed block all have vanishing radial rows. -/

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


section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {a : E}

def pullBoth (g : TwoForm F) (L : F →L[ℝ] F) : TwoForm F :=
  ((ContinuousLinearMap.compL ℝ F F ℝ).flip L).comp (g.comp L)

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 700000 in
theorem pullBoth_reg {g : E → TwoForm F} {L : E → F →L[ℝ] F}
    (hg : SmAt g a) (hL : SmAt L a) : SmAt (fun z ↦ pullBoth (g z) (L z)) a := by
  let J : (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ F F ℝ).flip
  have hJ : SmAt (fun z ↦ J (L z)) a := by
    have hd : Sm J := @ContinuousLinearMap.contDiff ℝ (F →L[ℝ] F)
      ((F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] ℝ)) _ _ _ _ _ ∞ J
    exact hd.contDiffAt.comp a hL
  exact hJ.clm_comp (hg.clm_comp hL)
end

set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 500000

namespace Flight
variable {A : Flight B p x} {a c : Phase d} {z : View d}


def firstError (A : Flight B p x) (a : Phase d) : TwoForm (Vec d) :=
  A.firstBlock a - gForm B p a.1
def lastError (A : Flight B p x) (a : Phase d) : TwoForm (Vec d) :=
  A.lastBlock a - gForm B p a.2
def moveError (A : Flight B p x) (a : Phase d) : TwoForm (Vec d) :=
  pullBoth (gForm B p a.2) (A.move a) - gForm B p a.1

theorem first_error (A : Flight B p x) (a : Phase d) (v w : Vec d) :
    A.firstError a v w = A.firstBlock a v w - gForm B p a.1 v w := rfl
theorem last_error (A : Flight B p x) (a : Phase d) (v w : Vec d) :
    A.lastError a v w = A.lastBlock a v w - gForm B p a.2 v w := rfl
theorem move_error (A : Flight B p x) (a : Phase d) (v w : Vec d) :
    A.moveError a v w = gForm B p a.2 (A.move a v) (A.move a w) - gForm B p a.1 v w := rfl

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem ValidPair.first_radial (h : A.ValidPair a) : Radial A.firstError A.startV a := by
  have hx := (hB.form_smooth h.close.sources.1).comp a contDiffAt_fst
  have ht := nabla_reg (π₀:=left d) hB h.close.sources.1 h.close.start_reg
  refine ⟨(hx.clm_comp (ht.clm_comp contDiffAt_const)).neg.sub hx,h.close.start_reg,
    ContinuousLinearMap.ext fun v ↦ ?_,fun v w ↦ ?_⟩
  · rw [first_error,h.first_row hB,sub_self,zero_apply]
  · rw [first_error,first_error,h.first_symm hB,gForm_symm]

theorem ValidPair.last_radial (h : A.ValidPair a) : Radial A.lastError A.endV a := by
  have hy := (hB.form_smooth h.close.sources.2).comp a contDiffAt_snd
  have ht := nabla_reg (π₀:=right d) hB h.close.sources.2 h.close.end_reg
  refine ⟨(hy.clm_comp (ht.clm_comp contDiffAt_const)).sub hy,h.close.end_reg,
    ContinuousLinearMap.ext fun v ↦ ?_,fun v w ↦ ?_⟩
  · rw [last_error,h.last_row hB,sub_self,zero_apply]
  · rw [last_error,last_error,h.last_symm hB,gForm_symm]

theorem ValidPair.move_rad (h : A.ValidPair a) : Radial A.moveError A.startV a := by
  have hx := (hB.form_smooth h.close.sources.1).comp a contDiffAt_fst
  have hy := (hB.form_smooth h.close.sources.2).comp a contDiffAt_snd
  have ht := nabla_reg (π₀:=right d) hB h.close.sources.2 h.close.end_reg
  have hm : SmAt A.move a := (ht.clm_comp contDiffAt_const).neg
  refine ⟨(pullBoth_reg hy hm).sub hx,h.close.start_reg,
    ContinuousLinearMap.ext fun v ↦ ?_,fun v w ↦ ?_⟩
  · rw [move_error,h.move_radial hB,h.move_inner hB,sub_self,zero_apply]
  · rw [move_error,move_error,gForm_symm B p a.1 v w,gForm_symm B p a.2 (A.move a v)]

end Flight

end Rays

end RobustWave
