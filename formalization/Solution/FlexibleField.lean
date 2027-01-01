module

public import Solution.MovingTangent

/-! Exact tangent continuation on the unit sphere and local stability of the nondegenerate slice. -/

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
variable {z : Site d} {j : Joint d} {l : Cov d} {q : Jet d}
  {a : Data d} {ρ : Vec d → ℝ} {b C : ℝ} {S F : Set (ℝ × X)}
  {U V : Set (Site d)} {H : TwoForm (Site d)} {G : TwoForm (Joint d)}


theorem scaled_triangular {r s : ℝ} (hs : s ≠ 0) :
    Function.Bijective (fun b : ℝ × ℝ ↦ (b.1,b.1*r+b.2*s)) := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,e⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,h⟩ := h
    rw [mul_right_cancel₀ hs (add_left_cancel h)]
  · rintro ⟨c,e⟩
    exact ⟨(c,(e-c*r)/s),by simp [div_mul_cancel₀ _ hs]⟩

theorem Flex.field (h : Flex B p x l v) (hB : Admissible B)
    (hx : x ∈ (chartAt (Vec d) p).target) :
    ∃ f : Data d → Vec d, f (x,l) = v ∧
      ∀ᶠ a in 𝓝 (x,l), SmAt f a ∧ Light B p a.1 a.2 (f a) := by
  obtain ⟨hv,u,hu,he⟩ := h
  have hi : Function.Bijective
      (fun c ↦ fderiv ℝ (twoEquations B p v u) ((x,l),0) (0,c)) := by
    simp only [two_df hB hx hv hu]
    exact scaled_triangular he
  obtain ⟨g,hg,hh,-⟩ := implicit_branch (two_reg hB hx v u l) hi
  refine ⟨adjust v u ∘ g,by simp [hg],?_⟩
  filter_upwards [hh] with a ha
  have hc := ha.2
  simp only [twoEquations,adjust_zero,hv.1,hv.2,Prod.mk.injEq] at hc
  exact ⟨(adjust_reg v u).contDiffAt.comp _ ha.1,by
    change gForm B p a.1 (adjust v u (g a)) (adjust v u (g a)) = 1
    linarith [hc.1],hc.2⟩

theorem Flex.stable (h : Flex B p x l v) (hB : Admissible B)
    (hx : x ∈ (chartAt (Vec d) p).target) :
    ∀ᶠ a in 𝓝 ((x,l),v), Light B p a.1.1 a.1.2 a.2 → Flex B p a.1.1 a.1.2 a.2 := by
  obtain ⟨-,u,hu,he⟩ := h
  let w := fun a : Data d × Vec d ↦ u - gForm B p a.1.1 a.2 u • a.2
  have hw : ContinuousAt w ((x,l),v) :=
    continuousAt_const.sub ((hB.form_cont continuousAt_fst.fst hx continuousAt_snd
      continuousAt_const).smul continuousAt_snd)
  have hh : ContinuousAt (fun a : Data d × Vec d ↦ a.1.2 (0,w a)) ((x,l),v) :=
    continuousAt_fst.snd.clm_apply (continuousAt_const.prodMk_nhds hw)
  have ht : l (0,w ((x,l),v)) ≠ 0 := by simpa [w,hu] using he
  filter_upwards [hh.eventually (isOpen_ne.mem_nhds ht)] with a ha hv
  exact ⟨hv,w a,by simp [w,hv.1],ha⟩

theorem Flex.extend (h : Flex B p x l v) (hB : Admissible B)
    (hx : x ∈ (chartAt (Vec d) p).target) :
    ∃ f : Data d → Vec d, f (x,l) = v ∧
      ∀ᶠ a in 𝓝 (x,l), SmAt f a ∧ Flex B p a.1 a.2 (f a) := by
  obtain ⟨f,hf,hh⟩ := h.field hB hx
  have ht := hh.self_of_nhds.1.continuousAt.tendsto
  rw [hf] at ht
  refine ⟨f,hf,?_⟩
  filter_upwards [hh,(tendsto_id.prodMk_nhds ht).eventually (h.stable hB hx)] with a ha he
  exact ⟨ha.1,he ha.2⟩

end Rays

end RobustWave
