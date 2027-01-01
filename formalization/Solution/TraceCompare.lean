module

public import Solution.TraceHit

/-! Direct comparison by Lipschitz continuity of the flow and of the evaluated face. -/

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
open Divide Optics Waves Lorentz.Repair
open scoped Classical
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {r : X → ℝ} {f : ℝ × X → ℝ} {A : MassLaw d X}
  {a b z : Site d} {ξ : Vec d} {u₀ : ℝ × X} {D : Beam d}

namespace Scene
variable (C : Scene B r f A)
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem later_tend :
    Tendsto (fun j : Base d × Base d ↦ C.T.later j.1 j.2.2.1)
      (𝓝 ((C.v,C.o),(C.v,C.o))) (𝓝 ((C.v,C.o),(0:ℝ))) := by
  rw [←C.forward.toFit.base hB,←C.T.later_self]
  exact C.T.later_reg.continuous.continuousAt.tendsto.comp
    (continuousAt_fst.prodMk_nhds continuousAt_snd.snd.fst)

theorem compare {σ : ℝ} {L : Lens B C.p C.o.2 C.v C.ρ σ} {T : Tube d}
    (h : Fit L T) :
    ∃ K > (0:ℝ), ∀ᶠ j in 𝓝 ((C.v,C.o),(C.v,C.o)), ∀ e : ℝ, C.close T j.1 j.2 e →
      C.F (C.T.flow (T.tracePoint j.2)) ≤ C.F (C.T.flow (C.T.later j.1 j.2.2.1)) + K*e ∧
      ‖C.T.flow (T.tracePoint j.2)-j.1.2‖ ≤ K*(|j.2.2.1-j.1.2.1|+e) := by
  have hg := C.T.flow_reg.prodMk (C.cost_reg C.T)
  obtain ⟨K,U,hU,hK⟩ := (hg.contDiffAt.of_le (m:=1) (by simp)
    (x:=((C.v,C.o),(0:ℝ)))).exists_lipschitzOnWith
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [(C.later_tend hB).eventually hU,
    continuousAt_fst.eventually ((C.forward.toFit.tends hB).eventually hU),
    continuousAt_snd.eventually ((h.tends hB).eventually hU),
    continuousAt_fst.eventually (C.forward.toFit.reset hB),C.travels hB h]
    with ⟨a,b⟩ hx ha hb hc ht e he
  dsimp only at *
  have hn := (norm_nonneg _).trans he.2
  have hd := (ht e he).1
  have h₁ := (hK.norm_sub_le hb hx).trans
    (mul_le_mul (show (K:ℝ) ≤ K+1 by simp) hd (norm_nonneg _) (by positivity))
  have h₂ := hK.norm_sub_le hb ha
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,max_le_iff,cost,
    Function.comp_apply] at h₁
  have hl := (norm_fst_le _).trans h₂
  dsimp only [Prod.fst_sub] at hl
  rw [hc.1] at hl
  refine ⟨by linarith only [(le_abs_self _).trans h₁.2],hl.trans ?_⟩
  apply mul_le_mul (by simp) _ (norm_nonneg _) (by positivity)
  rw [add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (C.T.later a b.2.1) _).trans
    (add_le_add hd (C.T.later_norm a _).le)

end Scene

end Rays

end RobustWave
