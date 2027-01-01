module

public import Solution.FramePrincipal

/-! Moving centers and diverging frequencies. A common estimate for terms below the highest order. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Measurement

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
open Layer Select Lorentz.Repair
open Waves (Slot)
variable {n d : ℕ} {u v w : Site d → Site d} {f g a b : Site d → ℝ} {x y z : Site d}
  {l h r s : ℝ} {i j : Slot n}
local notation "slot" => Lorentz.Repair.entry
open Packet (word word_cons word_nil)
variable {m : ℕ} {w₀ : List (Site d)} {w₁ : List (Field d)}
open Waves Real
variable {ι : Type*} {μ : Filter ι} {D : ι → Beam d} {Z : ι → Site d}
    {T : Tube d} {F : Op d} {P : Mark d}


structure Fast (μ : Filter ι) (D : ι → Beam d) (Z : ι → Site d) (T : Tube d) : Prop where
  large : Tendsto (fun i ↦ (D i).K) μ atTop
  valid : ∀ᶠ i in μ, (D i).Valid
  high : ∀ᶠ i in μ, (D i).K ^ 24 ≤ (D i).freq
  limit : ∃ z, Tendsto Z μ (𝓝 z)
  label : ∃ M, ∀ᶠ i in μ, ‖(D i).ξ‖ ≤ M
  center : ∀ᶠ i in μ, (D i).center = T.back ((D i).ξ,Z i)

theorem error_limit {g K : ι → ℝ} (hk : Tendsto K μ atTop)
    (hh : ∀ᶠ i in μ, |g i| ≤ (K i)⁻¹) : Tendsto g μ (𝓝 0) := by
  apply squeeze_zero_norm' _ (tendsto_inv_atTop_zero.comp hk)
  simpa only [Real.norm_eq_abs] using! hh

namespace Fast
variable (H : Fast μ D Z T)
include H

theorem cap (w : List (Site d)) :
    ∀ᶠ i in μ, (D i).Cap T w (Z i) := by
  obtain ⟨M,hM⟩ := H.label
  obtain ⟨z,hz⟩ := H.limit
  have ho := T.order_large.comp H.large
  have hn := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ho
  filter_upwards [H.valid,H.large.eventually T.order_valid,ho.eventually
    (eventually_ge_atTop w.length),hn.eventually (eventually_ge_atTop ‖w.get‖),
    hn.eventually (eventually_ge_atTop 1),hn.eventually (eventually_ge_atTop M),hM,
    hn.eventually (eventually_ge_atTop (‖z‖+1)),
    hz.norm.eventually (ge_mem_nhds (show ‖z‖ < ‖z‖+1 by linarith))]
    with i hv hb hl hu h₁ hm hξ hz' hz''
  exact ⟨hv,hb,hl,hu,h₁,hξ.trans hm,le_trans hz'' hz'⟩

theorem lower (hw : w₀.length < m) :
    Tendsto (fun i ↦ (D i).K^10 * (word w₀ ((D i).wave T) (Z i) / (D i).freq^m)) μ (𝓝 0) := by
  apply error_limit H.large
  filter_upwards [H.cap w₀,H.high] with i hi hl
  have hp := hi.pos
  have hf := hi.carrier
  have he : (D i).K^12 * (D i).freq^w₀.length ≤ (D i).freq^m := by
    have h₁ := (pow_le_pow_right₀ hi.high (by decide : 12 ≤ 24)).trans hl
    have h₂ := (one_le_pow₀ hi.high (n:=24)).trans hl
    apply (mul_le_mul_of_nonneg_right h₁ (pow_nonneg hf.le _)).trans
    rw [←pow_succ']
    exact pow_le_pow_right₀ h₂ hw
  have hn := hi.words.1
  rw [abs_of_pos hf] at hn
  rw [abs_mul,abs_of_pos (by positivity : 0 < (D i).K^10),abs_div,abs_of_pos (pow_pos hf _)]
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hn (pow_nonneg hf.le _))
    (pow_nonneg hp.le 10)).trans
  field_simp
  linarith only [he]

end Fast

end Rays.Measurement

end RobustWave
