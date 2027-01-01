module

public import Solution.Cropped

/-! The cylinder operator is unchanged by reversing directed radial distance. Each cropped half gives the same open central region. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞

open Layer.Table
variable {a : Row} {L : Symbol} {w k l P s r ρ c M η A B K G : ℝ}
  {x y : Cyl} {p q : Tone} {u v : Cyl → ℝ}
variable {e μ R d : ℝ}

variable {χ : ℝ → ℝ} {T D L₀ : ℝ}


def reflect (x : Cyl) : Cyl := (-x.1,x.2)
def reflectL : Cyl →L[ℝ] Cyl :=
  (-(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

theorem reflect_carries (v : Cyl) : Carries reflect v (reflect v) :=
  ⟨reflectL.contDiff,fun x ↦ DFunLike.congr_fun (reflectL.hasFDerivAt (x := x)).fderiv v⟩

theorem op_reflect (hu : Sm u) (r : ℝ) (x : Cyl) :
    op r (u ∘ reflect) x = op r u (reflect x) := by
  have he : reflect er = (-1:ℝ) • er := by simp [reflect,er]
  have ha : reflect ea = ea := by simp [reflect,ea]
  have ht : reflect et = et := by simp [reflect,et]
  rw [op,(reflect_carries er).second hu.contDiffAt,(reflect_carries ea).second hu.contDiffAt,
    (reflect_carries et).second hu.contDiffAt,he,ha,ht,second_scale hu.contDiffAt]
  norm_num [op]

theorem Approx.reflect (hu : Sm u) (h : Approx r A B D u (reflect x)) :
    Approx r A B D (u ∘ reflect) x := by
  unfold Approx at *
  rwa [op_reflect hu,Function.comp_apply]

theorem repeat_reflect (hu : Repeats P u) : Repeats P (u ∘ reflect) := by
  intro i j x
  have h : reflect (x+period P i j) = reflect x + period P i j := by
    simp [reflect,period,Prod.mk_add_mk]
  simp only [Function.comp_apply,h,hu i j _]

structure Half (R d P A B L T D : ℝ) (p : Tone) (u : Cyl → ℝ) : Prop where
  reg : ContDiff ℝ ∞ u
  repeats : Repeats P u
  center : ∀ x : Cyl, x.1 < L/T/4 → u x = p.model 0 0 x
  off : ∀ x : Cyl, 3*L ≤ x.1 → u x = 0
  error : ∀ x : Cyl, 0 ≤ x.1 → L ≤ R+d*x.1 →
    Approx (R+d*x.1) A B (Real.exp (-(L/4*T)) * (D*T^2)) u x

theorem Branch.to_half (H : Branch R d P A B L₀ M T p) (hL : 0 < L₀) (hB : 0 ≤ B)
    (hD : 0 < D) (he : TailBound M L₀ D) (hT : 1 ≤ T) (hA : |A| ≤ T^2) :
    ∃ u, Half R d P A B L₀ T D p u := by
  obtain ⟨w,hw,q,hq,l,hl,u,hu,hc,h⟩ := H.full
  refine ⟨crop L₀ w u,crop_reg hu.smooth _ _,crop_repeat hu.period _ _,fun x hx ↦ ?_,
    fun _ ↦ crop_off hL hw.2,fun _ hx hr ↦ hu.approx hL hB hD hl he hT hA hq hx hr⟩
  have hs : x.1 ≤ w := by linarith [hw.1]
  exact ((crop_before (u := u) hL hs).eq_of_nhds).trans (h x hx)

end Layers

end RobustWave
