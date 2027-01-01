module

public import Solution.TailBounds

/-! Cut off a half-annulus beyond the last interface. Before the cutoff the equation is exact. Beyond the interface the pure solution is a translated and rescaled tail. -/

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


def Approx (r A B D : ℝ) (u : Cyl → ℝ) (x : Cyl) :=
  ∃ V : ℝ, |V-A| ≤ B ∧ |op r u x - V*u x| ≤ D

theorem Fits.approx (h : Fits r A B u x) (hD : 0 ≤ D) : Approx r A B D u x := by
  obtain ⟨V,he,hb⟩ := h
  exact ⟨V,hb,by rwa [he,sub_self,abs_zero]⟩

theorem Approx.congr (h : Approx r A B D v x) (he : u =ᶠ[𝓝 x] v) : Approx r A B D u x := by
  unfold Approx at *
  rwa [op_congr he,he.eq_of_nhds]

def crop (L w : ℝ) (u : Cyl → ℝ) (x : Cyl) := cutoff L (x.1-w) * u x

theorem crop_reg (hu : Sm u) (L w : ℝ) : Sm (crop L w u) :=
  ((cutoff_reg L).comp (contDiff_fst.sub contDiff_const)).mul hu

theorem crop_repeat (hu : Repeats P u) (L w : ℝ) : Repeats P (crop L w u) := by
  intro i j x
  have he : (x+period P i j).1 = x.1 := by simp [period]
  simp only [crop,he,hu i j _]

theorem crop_off (hL : 0 < L₀) (hw : w ≤ 2*L₀) (hx : 3*L₀ ≤ x.1) :
    crop L₀ w u x = 0 := by rw [crop,cutoff_zero hL (by linarith),zero_mul]

theorem crop_before (hL : 0 < L₀) (hx : x.1 ≤ w) : crop L₀ w u =ᶠ[𝓝 x] u := by
  filter_upwards [continuous_fst.continuousAt.eventually
    (gt_mem_nhds (show x.1 < w+L₀/4 by linarith))] with y hy
  change y.1 < _ at hy
  rw [crop,cutoff_one hL (by linarith),one_mul]

theorem Segment.crop_after (U : Segment R d P A B w l p q u) (hx : w < x.1) (L₀ : ℝ) :
    crop L₀ w u =ᶠ[𝓝 x] rebase w l (edge (cutoff L₀) q) := by
  obtain ⟨t,ht,h⟩ := U.stop
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  change w < y.1 at hy
  have he : u y = rebase w l (q.model 0 0) y := by
    rw [rebase_model,add_zero,add_zero,h _ (by linarith)]
  rw [crop,he]
  change cutoff L₀ (y.1-w) * (Real.exp (-l) * q.model 0 0 (move w y)) =
    Real.exp (-l) * (cutoff L₀ (y.1-w) * q.model 0 0 (move w y))
  ring

theorem Segment.approx (U : Segment R d P A B w l p q u)
    (hL : 0 < L₀) (hB : 0 ≤ B) (hD : 0 < D) (hl : L₀/4*T ≤ l)
    (he : TailBound M L₀ D) (hT : 1 ≤ T) (hA : |A| ≤ T^2) (hq : Controlled q (M*T))
    (hx : 0 ≤ x.1) (hr : L₀ ≤ R+d*x.1) :
    Approx (R+d*x.1) A B (Real.exp (-(L₀/4*T)) * (D*T^2)) (crop L₀ w u) x := by
  rcases le_or_gt x.1 w with h|h
  · exact ((U.eqn x ⟨hx,h⟩).approx (by positivity)).congr (crop_before hL h)
  apply Approx.congr _ (U.crop_after h L₀)
  refine ⟨A,by rwa [sub_self,abs_zero],?_⟩
  rw [rebase_op (edge_reg (cutoff_reg _) _)]
  change |Real.exp (-l) * _ - A * (Real.exp (-l) * edge (cutoff L₀) q (move w x))| ≤ _
  rw [mul_left_comm A,← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hl))
    (he T _ A q (move w x) hT hr hA hq (sub_nonneg.mpr h.le)) (abs_nonneg _)
    (Real.exp_pos _).le

end Layers

end RobustWave
