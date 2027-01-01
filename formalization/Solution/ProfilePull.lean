module

public import Solution.TransportError

/-! Affine spacetime rescaling and the chain rule for the second order operator. The material derivative keeps the transverse coordinate fixed. -/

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
variable {F : Profile d} {c z p : Flat d} {K N : ℝ} {v : Vec d}

def drift (v : Vec d) : Flat d →L[ℝ] Vec d :=
  ContinuousLinearMap.snd ℝ ℝ (Vec d) - (ContinuousLinearMap.fst ℝ ℝ (Vec d)).smulRight v

def liftMap (K : ℝ) (v : Vec d) : Flat d →L[ℝ] Domain d :=
  (ContinuousLinearMap.fst ℝ ℝ (Vec d)).prod
    ((0 : Flat d →L[ℝ] Flat d).prod (K • drift v))

def place (K : ℝ) (v : Vec d) (c z : Flat d) : Domain d :=
  (0,(K⁻¹,v),0) + liftMap K v (z-c)

theorem place_apply (K : ℝ) (v : Vec d) (c z : Flat d) :
    place K v c z = (z.1-c.1,(K⁻¹,v),K • (z.2-c.2-(z.1-c.1) • v)) := by
  simp [place,liftMap,drift]

theorem place_der (K : ℝ) (v : Vec d) (c z : Flat d) :
    HasFDerivAt (place K v c) (liftMap K v) z := by
  have h := ((liftMap K v).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const c)).const_add ((0,(K⁻¹,v),0) : Domain d)
  exact h

theorem place_reg (K : ℝ) (v : Vec d) (c : Flat d) : Sm (place K v c) :=
  contDiff_const.add ((liftMap K v).contDiff.comp (contDiff_id.sub contDiff_const))

theorem liftMap_apply (K : ℝ) (v : Vec d) (u : Flat d) :
    liftMap K v u = (u.1,0,K • (u.2-u.1 • v)) := rfl

theorem liftMap_along (hK : K ≠ 0) (v : Vec d) (c z u : Flat d) :
    liftMap K v u = K • along u (place K v c z) := by
  simp [liftMap_apply,along,place_apply,Prod.smul_mk,hK]

theorem pull_D (hF : Sm F) (K : ℝ) (v : Vec d) (c u : Flat d) :
    D u (F ∘ place K v c) = (D (liftMap K v u) F) ∘ place K v c := by
  funext z
  rw [D,fderiv_comp _ (hF.differentiable (by simp) _) (place_der ..).differentiableAt,
    (place_der ..).fderiv]
  rfl

theorem pull_dir (hF : Sm F) (hK : K ≠ 0) (v : Vec d) (c u : Flat d) :
    D u (F ∘ place K v c) = fun z ↦ (K:ℂ) * (derivP u F ∘ place K v c) z := by
  rw [pull_D hF]
  funext z
  simp only [Function.comp_apply,derivP,D,liftMap_along hK v c z,map_smul,Complex.real_smul]

theorem pull_DD (hF : Sm F) (hK : K ≠ 0) (v : Vec d) (c u z : Flat d) :
    D u (D u (F ∘ place K v c)) z = (K:ℂ)^2 * derivP u (derivP u F) (place K v c z) := by
  simp only [pull_dir hF hK,D_cmul ((derivP_reg hF u).comp (place_reg K v c)),
    pull_dir (derivP_reg hF u) hK,pow_two,mul_assoc]
  rfl

theorem pull_box (hF : Sm F) (hK : K ≠ 0) (v : Vec d) (c z : Flat d) :
    box (F ∘ place K v c) z = (K:ℂ)^2 * squareP F (place K v c z) := by
  simp only [box,pull_DD hF hK,squareP,← Finset.mul_sum,mul_sub]

def speed (p : Flat d) : Vec d := (-p.1)⁻¹ • p.2

theorem pull_time (hF : Sm F) (K : ℝ) (hp : p.1 ≠ 0) (c z : Flat d) :
    D (flipT p) (F ∘ place K (speed p) c) z =
      ((-p.1 : ℝ):ℂ) * D (timeDir d) F (place K (speed p) c z) := by
  have he : liftMap K (speed p) (flipT p) = (-p.1) • timeDir d := by
    simp [liftMap_apply,flipT,speed,smul_inv_smul₀ hp,timeDir,Prod.smul_mk]
  rw [pull_D hF,he]
  simp only [Function.comp_apply,D,map_smul,Complex.real_smul]

def packet (k : ℕ) (K : ℝ) (p c : Flat d) :=
  carrier p * (series d k (K^2/(2*(-p.1))) ∘ place K (speed p) c)

theorem packet_reg (k : ℕ) (K : ℝ) (p c : Flat d) : Sm (packet k K p c) :=
  (carrier_reg _).mul ((series_reg ..).comp (place_reg ..))

theorem packet_error (k : ℕ) (hK : K ≠ 0) (hf : p.1 ≠ 0) (hp : form p p = -(N^2))
    (c z : Flat d) :
    error N (packet k K p c) z = carrier p z * ((K:ℂ)^2 * ((K^2/(2*(-p.1)) : ℝ):ℂ)^k *
      squareP (term d k) (place K (speed p) c z)) := by
  rw [packet,conjugate hp ((series_reg ..).comp (place_reg ..)),pull_box (series_reg ..) hK,
    pull_time (series_reg ..) K hf,← mul_assoc (2*Complex.I),
    series_error k (show 2*(-p.1) * (K^2/(2*(-p.1))) = K^2 by field_simp)]

end Packet

end RobustWave
