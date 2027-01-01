module

public import Solution.TraceSteps

/-! An interior reflection improves the face value. The exterior error is linear, and a hit forces the center to be near the wall. -/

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


theorem hit (hw : C.wall) :
    ∃ K > (0:ℝ), ∀ᶠ j in 𝓝 ((C.v,C.o),(C.v,C.o)), ∀ e : ℝ,
      C.close C.S j.1 j.2 e → 0 ≤ C.H j.1.2.2 → -e ≤ C.H j.2.2.2 →
      C.F j.2.2 ≤ C.F (C.T.flow (C.S.tracePoint j.2)) + K*e ∧
      C.H j.1.2.2 ≤ K*(|j.2.2.1-j.1.2.1|+e) ∧
      ‖j.2.2-j.1.2‖ ≤ K*(|j.2.2.1-j.1.2.1|+e) := by
  obtain ⟨k,hk,hh⟩ := C.rate_sign hB hw
  obtain ⟨p,hp,hc⟩ := C.forward.toFit.step hB
  obtain ⟨q,hq,hd⟩ := C.reverse.toFit.step hB
  let K := k + (2+k)*k + (q*(1+k)+1+p*(2+k))
  refine ⟨K,by unfold K; positivity,?_⟩
  filter_upwards [hh,continuousAt_fst.eventually hc,continuousAt_snd.eventually hd,
    continuousAt_fst.eventually (C.measure hB hw C.forward.toFit),
    continuousAt_snd.eventually (C.measure hB hw C.reverse.toFit),
    continuousAt_snd.eventually (C.jump hB hw),C.travels hB C.reverse.toFit]
    with ⟨a,b⟩ hs ha hb hu hv hj ht e h he hf
  dsimp only at *
  obtain ⟨h1,h2,h3,h4,h5⟩ := hs
  have hn := (norm_nonneg _).trans h.2
  have hK : k ≤ K := le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hl := (ht e h).2
  obtain ⟨hm,ho⟩ := Vertical.travel h1 h2 h3 (hu.symm ▸ he : 0 ≤ C.T.span a * C.rate C.T a)
    (hv.symm ▸ hf : -e ≤ C.S.span b * C.rate C.S b) hn hl
  let m := |b.2.1-a.2.1|+e
  have hm0 : 0 ≤ m := by unfold m; positivity
  have hm1 : e ≤ m := le_add_of_nonneg_left (abs_nonneg _)
  have hm2 : |C.S.span b| ≤ (1+k)*m := by
    change _ ≤ m+e*k at hm
    linarith only [hm,mul_le_mul_of_nonneg_right hm1 hk.le]
  have hm3 : |C.T.span a| ≤ (2+k)*m := by
    have hs := (abs_sub_le (C.T.span a) (C.S.span b) 0)
    rw [sub_zero,sub_zero,abs_sub_comm] at hs
    change _ ≤ m at hl
    linarith only [hs,hm2,hl]
  refine ⟨?_,?_,?_⟩
  · linarith only [hj,mul_le_mul_of_nonneg_left hf h4.le,
      mul_le_mul_of_nonneg_right (h5.trans hK) hn]
  · rw [←hu]
    apply (le_abs_self _).trans
    rw [abs_mul]
    apply (mul_le_mul hm3 h2 (abs_nonneg _) (by positivity)).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (le_add_of_le_of_nonneg (le_add_of_nonneg_left hk.le) (by positivity)) hm0
  · have hi := norm_sub_le_norm_sub_add_norm_sub b.2 (C.S.back b) a.2
    have hg := norm_sub_le_norm_sub_add_norm_sub (C.S.back b) (C.T.back a) a.2
    rw [norm_sub_rev (C.T.back a)] at hg
    have hk' : q*(1+k)+1+p*(2+k) ≤ K := le_add_of_nonneg_left (by positivity)
    refine hi.trans ((add_le_add hb (hg.trans (add_le_add h.2 ha))).trans ?_)
    apply le_trans _ (mul_le_mul_of_nonneg_right hk' hm0)
    linarith only [hm1,mul_le_mul_of_nonneg_left hm2 hq.le,mul_le_mul_of_nonneg_left hm3 hp.le]

end Scene

end Rays

end RobustWave
