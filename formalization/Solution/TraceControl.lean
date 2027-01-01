module

public import Solution.TraceCompare

/-! Combined estimates for either incident or reflected support on a fixed chart neighborhood. -/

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


structure Control (a b : Base d) (e c K : ℝ) : Prop where
  distance : ‖b.2-a.2‖ ≤ K*(|b.2.1-a.2.1|+e)
  face : C.F b.2 ≤ C.F a.2 - c*(b.2.1-a.2.1)^2 + K*e

theorem both :
    ∃ c > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ j in 𝓝 ((C.v,C.o),(C.v,C.o)), ∀ e : ℝ,
      0 ≤ C.H j.1.2.2 → -e ≤ C.H j.2.2.2 → |C.drift j.1| ≤ e →
      (C.close C.T j.1 j.2 e → C.Control j.1 j.2 e c K) ∧
      (C.wall → C.close C.S j.1 j.2 e → C.Control j.1 j.2 e c K ∧
        C.H j.1.2.2 ≤ K*(|j.2.2.1-j.1.2.1|+e)) := by
  obtain ⟨c,hc,hc'⟩ := C.loss hB
  obtain ⟨p,hp,hp'⟩ := C.compare hB C.forward.toFit
  obtain ⟨q,hq,hq'⟩ := C.compare hB C.reverse.toFit
  have hh : ∃ K > (0:ℝ), ∀ᶠ j in 𝓝 ((C.v,C.o),(C.v,C.o)), C.wall → ∀ e : ℝ,
      C.close C.S j.1 j.2 e → 0 ≤ C.H j.1.2.2 → -e ≤ C.H j.2.2.2 →
      C.F j.2.2 ≤ C.F (C.T.flow (C.S.tracePoint j.2)) + K*e ∧
      C.H j.1.2.2 ≤ K*(|j.2.2.1-j.1.2.1|+e) ∧
      ‖j.2.2-j.1.2‖ ≤ K*(|j.2.2.1-j.1.2.1|+e) := by
    by_cases hw : C.wall
    · obtain ⟨K,hK,ht⟩ := C.hit hB hw
      exact ⟨K,hK,ht.mono fun _ hy _ ↦ hy⟩
    exact ⟨1,one_pos,Eventually.of_forall fun _ h ↦ (hw h).elim⟩
  obtain ⟨k,hk,hs⟩ := hh
  let K := 1+p+q+k
  have hK : 0 < K := by unfold K; positivity
  have ht : Tendsto (fun j : Base d × Base d ↦ (j.1,j.2.2.1))
      (𝓝 ((C.v,C.o),(C.v,C.o))) (𝓝 ((C.v,C.o),C.o.1)) :=
    continuousAt_fst.prodMk_nhds continuousAt_snd.snd.fst
  refine ⟨c,hc,K,hK,?_⟩
  filter_upwards [ht.eventually hc',hp',hq',hs,continuousAt_snd.eventually
    (C.forward.toFit.reset hB)] with ⟨a,b⟩ hl ht hu hw hb e ha he hd
  dsimp only at *
  have hn := (abs_nonneg _).trans hd
  have hm := add_nonneg (abs_nonneg (b.2.1-a.2.1)) hn
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := ht e h
    rw [hb.1] at h₁ h₂
    have hk' : 1+p ≤ K := by unfold K; linarith only [hq,hk]
    exact ⟨h₂.trans (mul_le_mul_of_nonneg_right (by linarith only [hk']) hm),
      by linarith only [hl,h₁,hd,mul_le_mul_of_nonneg_right hk' hn]⟩
  intro h h'
  obtain ⟨h₁,h₂,h₃⟩ := hw h e h' ha he
  have hk' : 1+q+k ≤ K := by unfold K; linarith only [hp]
  have hb' := mul_le_mul_of_nonneg_right (show k ≤ K by linarith only [hk',hq]) hm
  exact ⟨⟨h₃.trans hb',by
    linarith only [hl,h₁,(hu e h').1,hd,mul_le_mul_of_nonneg_right hk' hn]⟩,h₂.trans hb'⟩

end Scene

end Rays

end RobustWave
