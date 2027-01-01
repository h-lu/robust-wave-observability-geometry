module

public import Solution.ReflectionDifferential

/-! Matching the differential from both sides of the hyperplane. The formula explicitly identifies all reflected directional derivatives. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Reflect

open Metric Real TopologicalSpace
open scoped Matrix
variable {k n : ℕ}

variable {m : ℕ}
local notation "V" => Vec (m+1)
local notation "I" => Fin (m+1)
local notation "Sm" => ContDiff ℝ ∞
local notation "D₊" => WallSobolev.closedHalf m
open WallSobolev
variable {f g : Vec (m+1) → ℝ} {x : Vec (m+1)} {j : Fin (m+1)} {M : ℝ}


def cov (b : I → ℝ) : V →L[ℝ] ℝ := ∑ i, b i • EuclideanSpace.proj i

theorem cov_apply (b : I → ℝ) (x : V) : cov b x = ∑ i, b i * x i := by
  simp only [cov,sum_apply,smul_apply,smul_eq_mul]
  rfl

theorem cov_id (T : V →L[ℝ] ℝ) : cov (fun i ↦ T (axis i)) = T := by
  ext x
  rw [cov_apply]
  conv_rhs => rw [←sum_axis x,map_sum]
  simp only [map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem axis_ext {A B : V →L[ℝ] ℝ} (h : ∀ i, A (axis i) = B (axis i)) : A = B := by
  rw [←cov_id A,←cov_id B]
  exact congrArg cov (funext h)

theorem meet (k : ℕ) (hf : Sm f) (hc : HasCompactSupport f) (hx : x 0 = 0) :
    fderiv ℝ (outside k f) x = fderiv ℝ f x := by
  apply axis_ext
  intro i
  rw [outside_axis k hf hc]
  simp only [outside,dilate_fixed _ hx,tsum_mul_right,moment,one_mul]
  simp [dd,EuclideanSpace.basisFun_apply,axis]

theorem outer_eq (k : ℕ) (f : V → ℝ) (hx : x 0 < 0) :
    extend k f =ᶠ[𝓝 x] outside k f := by
  filter_upwards [((EuclideanSpace.proj 0 : V →L[ℝ] ℝ).continuous.continuousAt
    (x:=x)).eventually (gt_mem_nhds hx)] with z hz
  exact negative k f (le_of_lt hz)

theorem inner_eq (k : ℕ) (f : V → ℝ) (hx : 0 < x 0) :
    extend k f =ᶠ[𝓝 x] f := by
  filter_upwards [((EuclideanSpace.proj 0 : V →L[ℝ] ℝ).continuous.continuousAt
    (x:=x)).eventually (lt_mem_nhds hx)] with z hz
  exact positive k f (le_of_lt hz)

theorem on_closed (k : ℕ) (hf : Sm f) (hc : HasCompactSupport f) (hx : 0 ≤ x 0) :
    HasFDerivAt (extend k f) (fderiv ℝ f x) x := by
  have h₁ := (hf.differentiable (by simp) x).hasFDerivAt
  rcases hx.eq_or_lt with hx|hx
  · have h₂ := (outside_diff k hf hc x).1.differentiableAt.hasFDerivAt
    rw [meet k hf hc hx.symm] at h₂
    have hp : HasFDerivWithinAt (extend k f) (fderiv ℝ f x) {x : V | 0 ≤ x 0} x :=
      h₁.hasFDerivWithinAt.congr (fun _ hz ↦ positive k f hz) (positive k f hx.le)
    have hn : HasFDerivWithinAt (extend k f) (fderiv ℝ f x) {x : V | x 0 ≤ 0} x :=
      h₂.hasFDerivWithinAt.congr (fun _ hz ↦ negative k f hz) (negative k f hx.ge)
    exact (hp.union hn).hasFDerivAt (Eventually.of_forall fun z ↦ le_total 0 (z 0))
  exact h₁.congr_of_eventuallyEq (inner_eq _ _ hx)

def slopes (k : ℕ) (f : V → ℝ) (x : V) : V →L[ℝ] ℝ :=
  cov (fun i ↦ extend (index k i) (dd f i) x)

theorem smooth_derivative (k : ℕ) (hf : Sm f) (hc : HasCompactSupport f) (x : V) :
    HasFDerivAt (extend k f) (slopes k f x) x := by
  unfold slopes
  rcases lt_or_ge (x 0) 0 with hx|hx
  · have he (i : I) : extend (index k i) (dd f i) x =
        fderiv ℝ (outside k f) x (axis i) := by
      rw [negative _ _ hx.le,outside_axis k hf hc]
    simp_rw [he,cov_id]
    exact (outside_diff k hf hc x).1.differentiableAt.hasFDerivAt.congr_of_eventuallyEq
      (outer_eq k f hx)
  have he (i : I) : extend (index k i) (dd f i) x = fderiv ℝ f x (axis i) := by
    rw [positive _ _ hx]
    simp [dd,EuclideanSpace.basisFun_apply,axis]
  simp_rw [he,cov_id]
  exact on_closed k hf hc hx

end Reflect

end RobustWave
