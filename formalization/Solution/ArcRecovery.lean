module

public import Solution.DirectionArc

/-! Homogeneous quadratic representation of the phase and recovery of a prescribed sine or cosine jet from a small angular neighborhood. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select
open Metric Module Real
variable {d : ℕ} {I : Type*} {r s a b K L τ : ℝ}
open Layer Lorentz.Repair
local notation "Sm" => ContDiff ℝ ∞
variable {f g : Flat d → ℝ} {z x y p : Flat d} {u h : ℝ}
variable {A : (I → ℝ) →ₗ[ℝ] Jet d} {j k : Jet d} {M : ℝ}
variable {e : Vec d} {freq alt l : ℝ}

namespace Arc
variable {v : Vec d} (C : Arc v e)

def coeff (freq l : ℝ) : Fin 3 → Row d :=
  let a := ((1:ℝ),phase freq l v)
  let b := (C.a,-freq*C.a,l • C.w)
  let c := ((1:ℝ),phase freq l e)
  ![a,(-2:ℝ) • a + (2:ℝ) • b, a + c - (2:ℝ) • b]

theorem quad_row (hs : s ∈ Icc (0:ℝ) 1) (freq l : ℝ) :
    quad (C.coeff freq l) s = C.den s • ((1:ℝ),phase freq l (C.dir s)) := by
  have hp : 0 < C.den s := by linarith [(C.den_bounds hs).1]
  rw [quad_eval]
  simp only [coeff,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,phase,
    Prod.mk_add_mk,Prod.mk_sub_mk,Prod.smul_mk,smul_eq_mul]
  apply Prod.ext
  · simp [den]; ring
  apply Prod.ext
  · simp [den]; ring
  · simp [dir]
    rw [smul_comm (C.den s),smul_inv_smul₀ hp.ne']
    unfold num; module

theorem endpoint (freq l : ℝ) :
    quad (C.coeff freq l) 1 = ((1:ℝ),phase freq l e) := by
  rw [C.quad_row (show (1:ℝ) ∈ Icc (0:ℝ) 1 by simp)]
  simp [dir,num,den]

theorem sample_step (hr : r ∈ Ioc (0:ℝ) (1/4)) (i : Fin 5) :
    r*grid i ∈ Icc (0:ℝ) 1 := by
  have hp := hr.1
  refine ⟨mul_nonneg hp.le (Nat.cast_nonneg _),?_⟩
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (grid_le i)) hp.le).trans
    (by linarith [hr.2])

def recovery (r : ℝ) := (5:ℝ) * (r⁻¹+4)^4

theorem recover (hr : r ∈ Ioc (0:ℝ) (1/4)) (hK : 0 ≤ K)
    (B : Row d →ₗ[ℝ] Row d →ₗ[ℝ] Jet d)
    (h : ∀ i : Fin 5, let z := ((1:ℝ),phase freq l (C.dir (r*grid i))); Makes A K (B z z)) :
    Makes A (recovery r * K) (B (1,phase freq l e) (1,phase freq l e)) := by
  rw [← C.endpoint freq l,← quartic hr.1]
  have he : recovery r * K =
      ((Finset.univ : Finset (Fin 5)).card:ℝ)*((r⁻¹+4)^4*K) := by simp [recovery,mul_assoc]
  rw [he]
  apply Makes.sum
  intro i _
  have hs := sample_step hr i
  rw [C.quad_row hs,map_smul,map_smul,LinearMap.smul_apply,smul_smul,smul_smul]
  apply (h i).scale hK
  have hd := C.den_bounds hs
  rw [abs_mul,abs_mul,abs_of_pos (show 0 < C.den (r*grid i) by linarith [hd.1]),mul_assoc]
  exact (mul_le_of_le_one_right (abs_nonneg _) (by nlinarith [hd.1,hd.2])).trans (factors hr.1 i)

theorem waves (hr : r ∈ Ioc (0:ℝ) (1/4)) (hK : 0 ≤ K)
    (h : ∀ i : Fin 5, Waves A K freq l (C.dir (r*grid i))) :
    Waves A (recovery r * K) freq l e := by
  constructor
  · have hcos (p : Flat d) : waveCos d (1,p) (1,p) = cosine p := by
      change (((1:ℝ)*1,0),-tensor p p) = _
      rw [mul_one]; rfl
    rw [← hcos]
    apply C.recover hr hK
    intro i
    simp only [hcos]; exact (h i).c
  · have hsin (p : Flat d) : waveSin d (1,p) (1,p) = sine p := by
      change firstJet ((1:ℝ) • p) = _
      rw [one_smul]; rfl
    rw [← hsin]
    apply C.recover hr hK
    intro i
    simp only [hsin]; exact (h i).s

end Arc

end Select

end RobustWave
