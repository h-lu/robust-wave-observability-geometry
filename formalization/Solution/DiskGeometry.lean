module

public import Solution.Flat
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Coordinate facts for Section 13. The disk wall is the unit circle in the frozen chart. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

open Metric
@[simp] theorem disk_D : disk.D = closedBall 0 1 :=
  closure_ball (0 : Vec 2) one_ne_zero

@[simp] theorem disk_wall : frontier disk.D = sphere 0 1 := by
  rw [disk_D,frontier_closedBall _ one_ne_zero]

theorem mem_disk {x : Vec 2} : x ∈ disk.D ↔ ‖x‖ ≤ 1 := by
  simp [mem_closedBall]

theorem mem_disk_wall {x : Vec 2} : x ∈ frontier disk.D ↔ ‖x‖ = 1 := by
  rw [disk_wall,mem_sphere,dist_zero_right]

theorem disk_isClosed : IsClosed disk.D := by rw [disk_D]; exact isClosed_closedBall
theorem disk_isCompact : IsCompact disk.D := by rw [disk_D]; exact isCompact_closedBall _ _
theorem disk_convex : Convex ℝ disk.D := by rw [disk_D]; exact convex_closedBall _ _

/-- Counterclockwise quarter turn. -/
def quarter (x : Vec 2) : Vec 2 := !₂[-x 1,x 0]

@[simp] theorem quarter_quarter (x : Vec 2) : quarter (quarter x) = -x := by
  ext i
  fin_cases i <;> simp [quarter]

@[simp] theorem norm_quarter (x : Vec 2) : ‖quarter x‖ = ‖x‖ := by
  have h : ‖quarter x‖^2 = ‖x‖^2 := by
    simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,quarter,add_comm]
  nlinarith [norm_nonneg (quarter x),norm_nonneg x]

@[simp] theorem inner_quarter (x : Vec 2) : ⟪x,quarter x⟫ = 0 := by
  simp [PiLp.inner_apply,Fin.sum_univ_two,quarter,mul_comm]
@[simp] theorem quarter_inner (x : Vec 2) : ⟪quarter x,x⟫ = 0 := by
  rw [real_inner_comm,inner_quarter]

theorem plane_decomp {x : Vec 2} (hx : ‖x‖ = 1) (y : Vec 2) :
    ⟪x,y⟫ • x + ⟪quarter x,y⟫ • quarter x = y := by
  have h : x 0 ^ 2 + x 1 ^ 2 = 1 := by
    have e : ‖x‖ ^ 2 = 1 := by rw [hx,one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two] at e
  ext i
  fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_two, quarter]
  · linear_combination y 0 * h
  · linear_combination y 1 * h

theorem orthonormal_norm_sq {x y : Vec 2} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ho : ⟪x,y⟫ = 0) (s t : ℝ) :
    ‖s • x + t • y‖ ^ 2 = s^2 + t^2 := by
  simp [norm_add_sq_real,real_inner_smul_right, real_inner_smul_left, norm_smul, Real.norm_eq_abs, hx,hy,ho]

theorem plane_pythagoras {x : Vec 2} (hx : ‖x‖ = 1) (y : Vec 2) :
    ⟪x,y⟫ ^ 2 + ⟪quarter x,y⟫ ^ 2 = ‖y‖ ^ 2 := by
  rw [← orthonormal_norm_sq hx (by simpa using hx) (inner_quarter x),plane_decomp hx]

/-- A global defining function for the closed disk, increasing outwards. -/
def diskDef (x : Vec 2) := ‖x‖^2 - 1

theorem diskDef_deriv (x v : Vec 2) : fderiv ℝ diskDef x v = 2 * ⟪x,v⟫ := by
  unfold diskDef
  erw [((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.sub_const 1).fderiv]
  simp [two_smul,two_mul]

theorem diskDef_wall {x : Vec 2} (hx : ‖x‖ = 1) : DefinesWall disk x diskDef := by
  change ContDiff ℝ ∞ diskDef ∧ diskDef x = 0 ∧ fderiv ℝ diskDef x ≠ 0 ∧
    ∀ᶠ y in 𝓝 x, y ∈ disk.D ↔ diskDef y ≤ 0
  refine ⟨(contDiff_id.norm_sq ℝ).sub contDiff_const, by simp [diskDef,hx], ?_,
    .of_forall fun y ↦ ?_⟩
  · intro h
    have he := diskDef_deriv x x
    simp [h,hx] at he
  · rw [mem_disk,diskDef]
    constructor <;> intro h <;> nlinarith [norm_nonneg y]

theorem out_disk {x : Vec 2} {t : ℝ} {f : ℝ × Vec 2 → ℝ}
    (hx : ‖x‖ = 1) (ho : OutNegative disk f t x) :
    fderiv ℝ f (t,x) (0,x) < 0 := by
  have h := ho diskDef (diskDef_wall hx)
  change fderiv ℝ f (t,x) (0,∑ i, ∑ j,
    ((metric disk x x)⁻¹ i j * fderiv ℝ diskDef x (axis j)) • axis i) < 0 at h
  have he : (∑ i, ∑ j, ((metric disk x x)⁻¹ i j * fderiv ℝ diskDef x (axis j)) • axis i) =
      (2 : ℝ) • x := by
    ext i
    fin_cases i <;> simp [disk,diskDef_deriv,Matrix.one_apply,ite_mul,ite_smul,axis,
      EuclideanSpace.inner_single_right]
  rw [he,show ((0 : ℝ),(2 : ℝ) • x) = (2 : ℝ) • ((0 : ℝ),x) by simp,
    map_smul, smul_eq_mul] at h
  linarith

end RobustWave
