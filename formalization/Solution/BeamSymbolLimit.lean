module

public import Solution.BeamSequence

/-! After division by the frequency to the order of differentiation the moving directions give their full product symbol, up to little-o of K⁻¹⁰. -/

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


def spread (T : Tube d) (b : Beam d) (z : Site d) :=
  T.factor (T.stop (b.knobs,(b.ξ,z),0))

def covector (T : Tube d) (b : Beam d) (z : Site d) := fderiv ℝ (T.phi b.ξ) z

def lead (T : Tube d) (b : Beam d) (z : Site d) (m : ℕ) (P : Mark d) :=
  spread T b z * P z (covector T b z) * tone b.freq b.shift m (T.phi b.ξ) z

def delta (T : Tube d) (b : Beam d) (z : Site d) (m : ℕ) (F : Op d) (P : Mark d) :=
  b.K^10 * (F (b.wave T) z / b.freq^m - lead T b z m P)

namespace Fast
variable (H : Fast μ D Z T)
include H

theorem main (w : List (Site d)) :
    Tendsto (fun i ↦ delta T (D i) (Z i) w.length (word w)
      (fun _ l ↦ (w.map l).prod)) μ (𝓝 0) := by
  apply error_limit H.large
  filter_upwards [H.cap w,H.high,H.center] with i hi hh hc
  have he : T.place (D i).knobs (D i).ξ (D i).center (Z i) =
      ((D i).knobs,((D i).ξ,Z i),0) := by simp [Tube.place,hc]
  have hb := hi.leading (by rw [he]; norm_num)
  have hp := hi.pos
  have hf := hi.carrier
  have hr : (D i).K^10 * ((D i).K * |(D i).ratio|) ≤ (D i).K⁻¹ := by
    have hg := (pow_le_pow_right₀ hi.high (by decide : 14 ≤ 24)).trans hh
    rw [Beam.ratio,abs_of_pos (by positivity : 0 < (D i).K^2 / (D i).freq)]
    field_simp
    linarith only [hg]
  rw [he] at hb
  have hs : T.symbol w ((D i).knobs,((D i).ξ,Z i),0) =
      (w.map (covector T (D i) (Z i))).prod := by
    simp only [Tube.symbol,funext (T.rateAt_eq _),covector,δ]
  rw [hs] at hb
  rw [delta,abs_mul,abs_of_pos (by positivity : 0 < (D i).K^10)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans hr

theorem limit_symbol (he : Expansion m F P) :
    Tendsto (fun i ↦ delta T (D i) (Z i) m F P) μ (𝓝 0) := by
  obtain ⟨z,hz⟩ := H.limit
  induction he with
  | @top c hc w hw =>
    subst m
    have h := ((hc.continuous.tendsto _).comp hz).mul (H.main w)
    rw [mul_zero] at h
    apply h.congr'
    exact Eventually.of_forall fun i ↦ by
      simp only [delta,lead,Function.comp_apply,Pi.mul_apply]; ring
  | @low c hc w hw =>
    have h := ((hc.continuous.tendsto _).comp hz).mul (H.lower hw)
    rw [mul_zero] at h
    apply h.congr'
    exact Eventually.of_forall fun i ↦ by
      simp only [delta,lead,Function.comp_apply,Pi.mul_apply,Pi.zero_apply]; ring
  | plus ha hb iha ihb =>
    have h := iha.add ihb
    rw [zero_add] at h
    exact h.congr' (Eventually.of_forall fun i ↦ by
      simp only [delta,lead,Pi.add_apply]; ring)
  | change _ he hp ih =>
    exact ih.congr' (Eventually.of_forall fun i ↦ by
      simp only [delta,lead,he _ ((D i).wave_reg T),hp])

theorem actions (hw : Regular w₁) :
    Tendsto (fun i ↦ delta T (D i) (Z i) w₁.length (act w₁) (highest w₁)) μ (𝓝 0) :=
  H.limit_symbol (Expansion.actions hw)

end Fast

end Rays.Measurement

end RobustWave
