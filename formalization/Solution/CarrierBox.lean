module

public import Solution.Pencil

/-! The massive plane wave and conjugation of the wave operator, in the sign convention of the repair step. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} 

open Aperture
variable {F G : Flat d → ℂ} {p : Flat d} {N : ℝ}

theorem carrier_reg (p : Flat d) : Sm (carrier p) :=
  Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (Select.cov p).contDiff).mul contDiff_const)

theorem D_cmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℂ} (hF : Sm F) (v : E) (a : ℂ) :
    D v (fun z ↦ a * F z) = fun z ↦ a * D v F z := by
  rw [show (fun z ↦ a * F z) = (fun _ ↦ a) * F from rfl,D_mul contDiff_const hF]
  funext z; simp [D]

theorem carrier_D (p v : Flat d) :
    D v (carrier p) = fun z ↦ ((pairing p v : ℂ)*Complex.I) * carrier p z := by
  funext z
  let A := Complex.ofRealCLM.comp (Select.cov p)
  have h := (A.hasFDerivAt (x := z)).mul_const Complex.I
  have ht := (Complex.hasDerivAt_exp _).comp_hasFDerivAt z h
  change fderiv ℝ (Complex.exp ∘ (fun z ↦ A z * Complex.I)) z v = _
  rw [ht.fderiv]
  simp only [smul_apply,smul_eq_mul]
  change carrier p z * (Complex.I * (pairing p v : ℂ)) = _
  ring

theorem carrier_DD (p v z : Flat d) :
    D v (D v (carrier p)) z = -((pairing p v : ℂ)^2) * carrier p z := by
  rw [carrier_D,D_cmul (carrier_reg p),carrier_D]
  linear_combination (pairing p v : ℂ)^2 * carrier p z * Complex.I_sq

theorem phase_form (e : Vec d) (he : ‖e‖ = 1) (freq l : ℝ) :
    form (phase freq l e) (phase freq l e) = l^2 - freq^2 := by
  rw [form_self]
  simp [Select.phase,norm_smul,he]

theorem carrier_box (hp : form p p = -(N^2)) (z : Flat d) :
    box (carrier p) z = (N:ℂ)^2 * carrier p z := by
  simp only [box,carrier_DD,pairing_tm,pairing_sp,← Finset.sum_mul,Finset.sum_neg_distrib,
    ← sub_mul]
  congr 1
  rw [form_self,EuclideanSpace.norm_sq_eq] at hp
  simp only [Real.norm_eq_abs,sq_abs] at hp
  exact_mod_cast (show -(∑ i, p.2 i ^ 2) - -p.1^2 = N^2 by linarith)

theorem D_flip (p : Flat d) (F : Flat d → ℂ) (z : Flat d) :
    D (flipT p) F z =
      (∑ i, (p.2 i : ℂ) * D (0,axis i) F z) - p.1 * D (1,0) F z := by
  have he : flipT p = (∑ i, p.2 i • ((0,axis i) : Flat d)) - p.1 • (1,0) := by
    apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,sum_axis,flipT]
  simp only [he,D,map_sum,map_sub,map_smul,Complex.real_smul]

def error (N : ℝ) (F : Flat d → ℂ) (z : Flat d) := box F z - (N:ℂ)^2*F z

theorem conjugate (hp : form p p = -(N^2)) (hF : Sm F) (z : Flat d) :
    error N (carrier p * F) z = carrier p z * (box F z + 2*Complex.I * D (flipT p) F z) := by
  rw [error,box_mul (carrier_reg p) hF,carrier_box hp,D_flip]
  simp only [carrier_D,pairing_tm,pairing_sp,Pi.mul_apply]
  have he : (∑ i, ((p.2 i : ℂ)*Complex.I*carrier p z)*D (0,axis i) F z) =
      (Complex.I*carrier p z) * ∑ i, (p.2 i : ℂ)*D (0,axis i) F z := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [he]
  ring

end Packet

end RobustWave
