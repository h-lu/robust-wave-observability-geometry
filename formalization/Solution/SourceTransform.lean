module

public import Solution.SmoothGates

/-! Exact spatial Fourier representation of the flux source and a quadratic estimate uniform in the supporting point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Aperture
open Real
open scoped FourierTransform
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {ξ η x : Vec d} {b t : ℝ} {Ω K S : Set (Vec d)}
    {f g : Vec d → ℂ} {u v : ℝ × Vec d → ℂ}
open Layers Layer
variable {e : Vec d} {z : ℝ × Vec d} {r a s m ρ : ℝ}
open Beam
namespace Cut
variable (C : Cut Ω K b) {p : Vec d}


def forcing (u : ℝ × Vec d → ℂ) := localize C.χ (box u)
def outside (u : ℝ × Vec d → ℂ) := localize C.ψ u

theorem forcing_strip (hu : Sm u) : Strip (C.forcing u) := C.localize_strip (box_reg hu)
theorem outside_strip (hu : Sm u) : Strip (C.outside u) :=
  (spatial_strip C.smooth C.comp').mul hu

theorem off_loc {χ : Vec d → ℝ} (u : ℝ × Vec d → ℂ) (s : ℝ) (x : Vec d)
    (hx : x ∉ tsupport χ) : part (localize χ u) s x = 0 := by
  simp [part,localize,spatial,image_eq_zero_of_notMem_tsupport hx]

def term (M : Params d → Vec d → ℝ) (v : ℝ × Vec d → ℂ) (q : Params d) :=
  cx (M q) * part v q.1

theorem term_slice {M : Params d → Vec d → ℝ} (hM : Sm (Function.uncurry M))
    (hv : Strip v) (q : Params d) : Slice (term M v q) :=
  ⟨(mult_reg hM _).mul (hv.slice _).reg,(hv.slice _).supp.mul_left⟩

def rhs (u : ℝ × Vec d → ℂ) (q : Params d) (ξ : Vec d) (ρ : ℝ) :=
  𝓕 (term C.front (C.forcing u) q) ξ + 𝓕 (term C.low (C.outside u) q) ξ +
    (ρ : ℂ) * Complex.I * 𝓕 (term C.high (C.outside u) q) ξ

theorem source_integral (ha : aligned e ξ ρ) (p : Vec d) (hu : Sm u) (s : ℝ) :
    (∫ x, source (C.test e p ρ) u (s,x)) = phase ρ s * C.rhs u (s,e,p) ξ ρ := by
  let q := (s,e,p)
  have h₁ := Slice.osc_int (term_slice C.front_reg (C.forcing_strip hu) q) ξ
  have h₂ := Slice.osc_int (term_slice C.low_reg (C.outside_strip hu) q) ξ
  have h₃ := Slice.osc_int (term_slice C.high_reg (C.outside_strip hu) q) ξ
  rw [rhs,osc_fourier,osc_fourier,osc_fourier,← integral_add h₁ h₂,
    ← integral_const_mul ((ρ:ℂ)*Complex.I)]
  erw [← integral_add (h₁.add h₂) (h₃.const_mul ((ρ:ℂ)*Complex.I)),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [C.source_value ha]
  simp only [q,term,part,cx,Pi.add_apply,Pi.mul_apply,forcing,outside]
  ring

def target (u : ℝ × Vec d → ℂ) (s : ℝ) (ξ : Vec d) :=
  env (part (C.forcing u) s) ξ + env (part (C.outside u) s) ξ

theorem target_nn (u : ℝ × Vec d → ℂ) (s : ℝ) (ξ : Vec d) : 0 ≤ C.target u s ξ :=
  add_nonneg (env_nonneg _ _) (env_nonneg _ _)

theorem three_bound {a b c : ℂ} :
    ‖a+b+c‖^2 ≤ 3 * (‖a‖^2 + ‖b‖^2 + ‖c‖^2) := by
  have h := (norm_add_le (a+b) c).trans (add_le_add_left (norm_add_le _ _) _)
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  nlinarith [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖b‖-‖c‖),sq_nonneg (‖a‖-‖c‖)]

theorem source_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u : ℝ × Vec d → ℂ, Sm u → ∀ q ∈ C.points, ∀ ξ ρ,
      ‖C.rhs u q ξ ρ‖^2 ≤ A * (1+ρ^2) * C.target u q.1 ξ := by
  obtain ⟨a,ha,h₁⟩ := C.control_exists C.front_reg C.comp
  obtain ⟨l,hl,h₂⟩ := C.control_exists C.low_reg C.comp'
  obtain ⟨k,hk,h₃⟩ := C.control_exists C.high_reg C.comp'
  refine ⟨3*(a+l+k),by positivity,?_⟩
  intro u hu q hq ξ ρ
  have hf := h₁ q hq _ ((C.forcing_strip hu).slice q.1) (off_loc _ _) ξ
  have hg := h₂ q hq _ ((C.outside_strip hu).slice q.1) (off_loc _ _) ξ
  have hh := h₃ q hq _ ((C.outside_strip hu).slice q.1) (off_loc _ _) ξ
  let F := env (part (C.forcing u) q.1) ξ
  let G := env (part (C.outside u) q.1) ξ
  have hF : 0 ≤ F := env_nonneg _ _
  have hG : 0 ≤ G := env_nonneg _ _
  refine le_trans three_bound ?_
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hf hg) (mul_le_mul_of_nonneg_left hh (sq_nonneg ρ))) (by norm_num : (0:ℝ) ≤ 3)) ?_
  change 3 * (a*F + l*G + ρ^2*(k*G)) ≤ 3*(a+l+k)*(1+ρ^2)*(F+G)
  have h₁' : a*F + l*G ≤ (a+l+k)*(F+G) := by
    nlinarith [mul_nonneg ha hG,mul_nonneg hl hF,mul_nonneg hk (add_nonneg hF hG)]
  have h₂' : k*G ≤ (a+l+k)*(F+G) := by
    nlinarith [mul_nonneg hk hF,mul_nonneg (add_nonneg ha hl) (add_nonneg hF hG)]
  linarith [mul_le_mul_of_nonneg_left h₂' (sq_nonneg ρ)]

end Cut

end Aperture

end RobustWave
