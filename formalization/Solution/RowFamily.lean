module

public import Solution.RecoveredRows

/-! Joint finite differentiability of spatial rows with Banach parameters. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ}
local notation "V" => Vec d
local notation "I" => Fin d
local notation "e" => @axis d
variable {f g r a b w : Vec d → ℝ} {x y z u v : Vec d}
open Rays.Divide
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {k : ℕ} {F G W : H → Vec d → ℝ} {p : H}


def Vary (k : ℕ) (F : H → V → ℝ) := ContDiff ℝ k F.uncurry

namespace Vary

theorem cont (h : Vary k F) : Continuous F.uncurry := ContDiff.continuous h

theorem lower (h : Vary k F) {l : ℕ} (hle : l ≤ k) : Vary l F :=
  ContDiff.of_le h (by exact_mod_cast hle)

theorem atParam (h : Vary k F) (p : H) : ContDiff ℝ k (F p) :=
  ContDiff.comp (f:=fun x ↦ (p,x)) (g:=F.uncurry) h (contDiff_const.prodMk contDiff_id)

theorem fixed (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] (hf : Sm f) (k : ℕ) :
    Vary k (fun _ : H ↦ f) := (hf.comp contDiff_snd).of_le (by simp)

theorem sub (hf : Vary k F) (hg : Vary k G) : Vary k (fun p ↦ F p - G p) :=
  ContDiff.sub hf hg

theorem add (hf : Vary k F) (hg : Vary k G) : Vary k (fun p ↦ F p + G p) :=
  ContDiff.add hf hg

theorem mul (hf : Vary k F) (hg : Vary k G) : Vary k (fun p ↦ F p * G p) :=
  ContDiff.mul hf hg

theorem sum {α : Type*} {s : Finset α} {Y : α → H → V → ℝ} (hf : ∀ i, Vary k (Y i)) :
    Vary k (fun p ↦ ∑ i ∈ s, Y i p) := by
  unfold Vary Function.uncurry
  simp only [Finset.sum_apply]
  exact ContDiff.sum fun i _ ↦ hf i

theorem dir (hf : Vary (k+1) F) (v : V) : Vary k (fun p ↦ δ v (F p)) := by
  have he (p : H) (x : V) : δ v (F p) x = fderiv ℝ F.uncurry (p,x) (0,v) := by
    have hh := (ContDiff.differentiable hf (by simp) (p,x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) p x)
    exact DFunLike.congr_fun hh.fderiv v
  have h : ContDiff ℝ k (fderiv ℝ F.uncurry) :=
    ContDiff.fderiv_right hf (by simp)
  unfold Vary Function.uncurry
  simp only [he]
  exact h.clm_apply contDiff_const

theorem act (hf : Vary (k+2) F) (P : Model d) :
    Vary k (fun p ↦ P.op (F p)) := by
  have h : Vary (k+1) F := hf.lower (by omega)
  exact (hf.lower (by omega)).sub ((sum (fun i ↦ sum fun j ↦
    (fixed H (P.reg i j) _).mul ((hf.dir (e j)).dir (e i)))).add
    (sum fun i ↦ (fixed H (P.smooth i) _).mul (h.dir (e i))))

end Vary

end Recovery

end RobustWave
