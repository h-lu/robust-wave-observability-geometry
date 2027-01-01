module

public import Solution.FirstVariation

/-! Smooth half squared length, its full derivative and the two eikonal identities. -/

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


namespace Flight
variable {A : Flight B p x} {a c : Phase d} {z : View d}


def action (A : Flight B p x) (a : Phase d) := kinetic B p (A.aim a)
def startV (A : Flight B p x) (a : Phase d) := (A.aim a).2
def endV (A : Flight B p x) (a : Phase d) := A.vel (A.aim a,1)

theorem Close.sources (h : A.Close a) :
    a.1 ∈ (chartAt (Vec d) p).target ∧ a.2 ∈ (chartAt (Vec d) p).target :=
  ⟨h.fst ▸ h.1.start,h.last ▸ h.1.finish⟩

theorem Close.start_reg (h : A.Close a) : SmAt A.startV a := h.2.2.snd

theorem Close.end_reg (h : A.Close a) : SmAt A.endV a :=
  A.vel_reg.contDiffAt.comp a (h.2.2.prodMk contDiffAt_const)

theorem Close.start_energy (h : A.Close a) :
    gForm B p a.1 (A.startV a) (A.startV a) = 2 * A.action a := by
  unfold action kinetic startV
  rw [h.fst]
  ring

theorem Close.end_df (h : A.Close a) (c : Phase d) :
    fderiv ℝ A.endMap (A.aim a) (fderiv ℝ A.aim a c) = c := by
  have hd := (A.end_reg.differentiable (by simp) _).hasFDerivAt.comp a
    (h.2.2.differentiableAt (by simp)).hasFDerivAt
  exact (DFunLike.congr_fun ((hd.congr_of_eventuallyEq h.2.1.symm).unique
    (hasFDerivAt_id (𝕜:=ℝ) a)) c)

theorem end_components (A : Flight B p x) (a c : Phase d) :
    fderiv ℝ A.endMap a c = (c.1,fderiv ℝ A.pos (a,1) (c,0)) := by
  have h₂ : DifferentiableAt ℝ (fun a ↦ A.pos (a,1)) a :=
    (A.pos_reg.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
  have h₁ := (hasFDerivAt_id (𝕜:=ℝ) a).fst
  change HasFDerivAt (fun a : Phase d ↦ (id a).1) _ a at h₁
  rw [←slice_df A.pos_reg]
  exact DFunLike.congr_fun (h₁.prodMk h₂.hasFDerivAt).fderiv c

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

omit [IsManifold (Iₑ d) ∞ X] in
theorem Close.reg (h : A.Close a) : SmAt A.action a :=
  (kinetic_reg hB h.1.start).comp a h.2.2

theorem Close.end_energy (h : A.Close a) :
    gForm B p a.2 (A.endV a) (A.endV a) = 2 * A.action a := by
  unfold action
  rw [←h.1.conserve hB (right_mem_Icc.mpr zero_le_one)]
  change _ = 2 * (gForm B p (A.pos (A.aim a,1)) (A.endV a) (A.endV a) / 2)
  rw [h.last]
  ring

theorem Close.df (h : A.Close a) (c : Phase d) :
    fderiv ℝ A.action a c =
      gForm B p a.2 (A.endV a) c.2 - gForm B p a.1 (A.startV a) c.1 := by
  have he := h.end_df c
  simp only [A.end_components,Prod.ext_iff] at he
  have hd := ((kinetic_reg hB h.1.start).differentiableAt (by simp)).hasFDerivAt.comp a
    (h.2.2.differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (kinetic B p ∘ A.aim) a c = _
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,h.1.variation hB,he.1,he.2,h.last,h.fst]
  rfl

end Flight

end Rays

end RobustWave
