module

public import Solution.ModerateGerm

/-! Uniform division at a regular zero, including uniqueness for any continuous quotient. -/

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
open Rays Lorentz.Repair Packet
variable {ι : Type*} {R₁ : Scale ι} {W : Weight R₁} {Z : Track d (Vec d) W}
   {F G : Family ι (Vec d)} {c : Bool}
open Rays.Divide
variable {z₀ : Site d} {ρ : Site d → ℝ}


theorem positive_frequent (hr : Divide.Regular ρ z₀) (hz : ρ z₀ = 0) :
    ∃ᶠ y in 𝓝 z₀, 0 < ρ y := by
  by_contra hn
  rw [not_frequently] at hn
  have hh : IsLocalMax ρ z₀ := hn.mono fun _ h ↦ (le_of_not_gt h).trans_eq hz.symm
  obtain ⟨v,hv⟩ := hr hz
  exact hv (by rw [hh.fderiv_eq_zero,zero_apply])

theorem Mild.split (hf : Mild W z₀ F) (ht : Thin R₁)
    (hr : Divide.Regular ρ z₀) (hs : Sm ρ)
    (hz : ∀ᶠ z in 𝓝 z₀, ∀ i, ρ z = 0 → F i z = 0) :
    ∃ G, Mild W z₀ G ∧ ∀ᶠ y in 𝓝 z₀, ∀ i, ρ y * G i y = F i y := by
  obtain ⟨H,hh,he⟩ := hf
  obtain ⟨M⟩ := hr.method hs
  refine ⟨_,⟨_,hh.divide ht M,Eventually.of_forall fun _ _ ↦ rfl⟩,?_⟩
  filter_upwards [M.divide _ (hz.and he),he] with z h₁ h₂ i
  exact (h₁ _ (hh.reg i) (fun y hy he ↦ (hy.2 i).symm.trans (hy.1 i he))).trans (h₂ i).symm

theorem Mild.divide (hf : Mild W z₀ F) (ht : Thin R₁)
    (hr : Divide.Regular ρ z₀) (hs : Sm ρ)
    (hg : ∀ᶠ z in 𝓝 z₀, ∀ i, ContinuousAt (G i) z)
    (he : ∀ᶠ z in 𝓝 z₀, ∀ i, ρ z * G i z = F i z) :
    Mild W z₀ G := by
  obtain ⟨H,⟨J,hj,heq⟩,hh⟩ := hf.split ht hr hs
    (he.mono fun _ hu i hz ↦ by rw [←hu,hz,zero_mul])
  refine ⟨J,hj,?_⟩
  have ha : ∀ᶠ z in 𝓝 z₀, ρ z ≠ 0 → ∀ i, G i z = J i z := by
    filter_upwards [hh,he,heq] with z h₁ h₂ h₃ hn i
    exact (mul_left_cancel₀ hn ((h₂ i).trans (h₁ i).symm)).trans (h₃ i)
  filter_upwards [ha.eventually_nhds,hr.near hs,hg] with z h₁ h₂ h₃ i
  by_cases hz : ρ z = 0
  · apply tendsto_nhds_unique_of_frequently_eq (h₃ i).tendsto (hj.reg i).continuous.continuousAt.tendsto
    exact ((positive_frequent h₂ hz).and_eventually h₁).mono fun _ h ↦ h.2 h.1.ne' i
  exact h₁.self_of_nhds hz i

end Recovery

end RobustWave
