module

public import Solution.SumContact

/-! Transfer to the original closed sets by shifting the maximizer along with the test point. The two diagonal blocks can be evaluated without taking a matrix limit. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Sums

open Metric Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {x : E} {f : E → ℝ} {g : E → E →L[ℝ] ℝ}
    {L : E →L[ℝ] E →L[ℝ] ℝ} {p q : E →L[ℝ] ℝ} {r C : ℝ}

variable {A R H Q : Bi E} {δ : ℝ}

def Lower (S : Set E) (z : E) (p : E →L[ℝ] ℝ) (H : Bi E) : Prop :=
  ∀ᶠ y in 𝓝[S] z, 0 ≤ p (y-z) + H (y-z) (y-z)/2

theorem transfer (hs : IsCompact S) {z : E}
    (he : env S p A x = entry p A x z)
    (hh : Expansion (env S p A) q x L)
    (hc : ∀ x, ‖x‖^2 ≤ Q x x) (hd : 0 < δ) :
    Lower S z (p+q) (L + (2*δ) • Q) := by
  have ht : Tendsto (fun y ↦ y-z) (𝓝[S] z) (𝓝 (0:E)) := by
    simpa using ((continuous_id.sub continuous_const).tendsto z
      (f:=fun y : E ↦ y-z)).mono_left (nhdsWithin_le_nhds (s:=S))
  filter_upwards [ht.eventually (hh.small δ hd),self_mem_nhdsWithin] with y hy hY
  have hl := env_transfer hs he (k:=y-z) (by rwa [add_sub_cancel])
  have hv := mul_le_mul_of_nonneg_left (hc (y-z)) hd.le
  simp only [add_apply,smul_apply,smul_eq_mul]
  linarith [le_abs_self (env S p A (x+(y-z))-env S p A x-q (y-z)-L (y-z) (y-z)/2)]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {T : Set F}

def Separate (H : Bi (E × F)) : Prop :=
  ∀ u v, H (u,v) (u,v) = H (u,0) (u,0) + H (0,v) (0,v)

theorem Separate.smul {H : Bi (E × F)} (h : Separate H) (a : ℝ) : Separate (a • H) := by
  intro u v
  simp only [smul_apply,smul_eq_mul,h u v,mul_add]

theorem Separate.add {H Q : Bi (E × F)} (h : Separate H) (k : Separate Q) :
    Separate (H+Q) := by
  intro u v
  simp only [add_apply,h u v,k u v]
  ring

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {M D : Bi (E × F)} {P : E × F →L[ℝ] ℝ}

theorem Model.split (hs : IsCompact S) (ht : IsCompact T)
    (h : Model (S ×ˢ T) P M D δ) (hd : Separate D) (hr : 0 < r) :
    ∃ z ∈ S ×ˢ T, ∃ q L, ‖z‖ ≤ 2*r ∧ ‖q-P‖ ≤ (1+‖sym (M+(2*δ) • D)‖)*r ∧
      Lower (S ×ˢ T) z q L ∧ Separate L ∧
      ∀ v, L v v/2 ≤ M v v + 3*δ*D v v := by
  obtain ⟨x,z,q,L,hz,hz',hq,he,hh,hu⟩ := h.contact hr
  have ha := hd.smul (scale M δ)
  have hl : Separate L := by
    intro u v
    have hsplit : (u,v) = (u,0) + (0,v) := by simp
    rw [hsplit]
    apply hh.rect
    intro t
    have h₁ := rect_env hs ht h.zero.1 h.zero.2 P _ ha
      (x + t • ((u,0)+(0,v))) x
    obtain ⟨a,b⟩ := x
    simpa [Prod.smul_mk,Prod.mk_add_mk] using h₁
  refine ⟨z,hz,P+q,L+(2*δ) • D,hz',by simpa using hq,
    transfer h.compact he hh h.coercive h.positive,hl.add (hd.smul _),?_⟩
  intro v
  simp only [add_apply,smul_apply,smul_eq_mul]
  linarith [hu v]

end Sums

end RobustWave
