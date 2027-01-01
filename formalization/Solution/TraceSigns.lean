module

public import Solution.TraceSlopes

/-! Dividing by signed travel gives bounded nonvanishing wall slopes through the reflection point. -/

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


def rate (T : Tube d) (a : Base d) := Vertical.sec (C.height T) (T.tracePoint a)
def rebate (a : Base d) :=
  (Vertical.sec (C.cost C.T) (C.S.tracePoint a) - Vertical.sec (C.cost C.S) (C.S.tracePoint a))
    / C.rate C.S a

omit hB [IsManifold (Iₑ d) ∞ X] in
theorem rate_reg (T : Tube d) : Sm (C.rate T) :=
  (Vertical.sec_reg (C.height_reg T)).comp T.tracePoint_reg

theorem measure (hw : C.wall) {σ : ℝ} {L : Lens B C.p C.o.2 C.v C.ρ σ} {T : Tube d}
    (h : Fit L T) :
    ∀ᶠ a in 𝓝 (C.v,C.o), T.span a * C.rate T a = C.H a.2.2 := by
  have ht := (h.tends hB).fst_nhds
  filter_upwards [h.reset hB,ht.eventually h.initial,ht.snd_nhds.snd_nhds.eventually
    (C.profile.level hB C.factor (C.edge hw).1)] with a ha hb hc
  have he := Vertical.sec_eq (C.height_reg T) (T.tracePoint a).1 (T.tracePoint a).2
  rw [Prod.mk.eta,height,Function.comp_apply,Function.comp_apply,ha.1,hb] at he
  change T.span a * C.rate T a = C.H a.2.2 - C.H (T.back a).2 at he
  rw [show C.H (T.back a).2 = 0 from hc.mpr ha.2.2,sub_zero] at he
  exact he

theorem rate_at (hw : C.wall) :
    C.rate C.T (C.v,C.o) = -C.sine ∧ C.rate C.S (C.v,C.o) = C.sine := by
  rw [rate,rate,C.forward.toFit.base hB,C.reverse.toFit.base hB]
  exact C.height_slopes hB hw

theorem rebate_reg (hw : C.wall) :
    SmAt C.rebate (C.v,C.o) ∧ 0 < C.rebate (C.v,C.o) := by
  have he := (C.rate_at hB hw).2
  refine ⟨(((Vertical.sec_reg (C.cost_reg C.T)).sub (Vertical.sec_reg (C.cost_reg C.S))).comp
    C.S.tracePoint_reg).contDiffAt.div (C.rate_reg _).contDiffAt (he.trans_ne C.sine_ne),?_⟩
  rw [rebate,he,C.reverse.toFit.base hB,C.cost_jump hB,
    show 2*C.sine*fderiv ℝ C.F C.o (0,C.n)/C.sine = 2*fderiv ℝ C.F C.o (0,C.n)
      by have := C.sine_ne; field_simp]
  exact mul_pos (by norm_num) (C.edge hw).2

theorem rate_sign (hw : C.wall) :
    ∃ K > (0:ℝ), ∀ᶠ b in 𝓝 ((C.v,C.o),(C.v,C.o)),
      C.rate C.T b.1 * C.rate C.S b.2 < 0 ∧ |C.rate C.T b.1| ≤ K ∧
      |C.rate C.S b.2|⁻¹ ≤ K ∧ 0 < C.rebate b.2 ∧ C.rebate b.2 ≤ K := by
  obtain ⟨ha,hb⟩ := C.rate_at hB hw
  have ht := (C.rate_reg C.T).continuous.continuousAt.comp
    (continuousAt_fst (p:=((C.v,C.o),(C.v,C.o))))
  have hs := (C.rate_reg C.S).continuous.continuousAt.comp
    (continuousAt_snd (p:=((C.v,C.o),(C.v,C.o))))
  have hr := (C.rebate_reg hB hw).1.continuousAt.tendsto.comp
    (continuousAt_snd (p:=((C.v,C.o),(C.v,C.o))))
  have hn : C.rate C.T (C.v,C.o) * C.rate C.S (C.v,C.o) < 0 := by
    rw [ha,hb,neg_mul,←sq]
    exact neg_neg_of_pos (sq_pos_of_ne_zero C.sine_ne)
  obtain ⟨K,hK⟩ := exists_gt (max 0 (max |C.rate C.T (C.v,C.o)|
    (max |C.rate C.S (C.v,C.o)|⁻¹ (C.rebate (C.v,C.o)))))
  simp only [max_lt_iff] at hK
  refine ⟨K,hK.1,?_⟩
  filter_upwards [(ht.mul hs).eventually (gt_mem_nhds hn),ht.abs.eventually (gt_mem_nhds hK.2.1),
    (hs.abs.inv₀ (abs_ne_zero.mpr (hb.trans_ne C.sine_ne))).eventually (gt_mem_nhds hK.2.2.1),
    hr.eventually (lt_mem_nhds (C.rebate_reg hB hw).2),
    hr.eventually (gt_mem_nhds hK.2.2.2)] with b h1 h2 h3 h4 h5
  exact ⟨h1,h2.le,h3.le,h4,h5.le⟩

end Scene

end Rays

end RobustWave
