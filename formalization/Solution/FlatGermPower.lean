module

public import Solution.GermFactor

/-! Arbitrary powers of the defining function divide the ordered derivatives of an interior-zero family. -/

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


def InsideZero (ρ : Site d → ℝ) (z : Site d) (F : Family ι (Vec d)) :=
  ∀ᶠ y in 𝓝 z, 0 < ρ y → ∀ i, F i y = 0

theorem Mild.smooth (hf : Mild W z₀ F) : ∀ᶠ y in 𝓝 z₀, ∀ i, SmAt (F i) y := by
  obtain ⟨G,hg,he⟩ := hf
  exact he.eventually_nhds.mono fun y hy i ↦ (hg.reg i).contDiffAt.congr_of_eventuallyEq
    (hy.mono fun _ h ↦ h i)

theorem InsideZero.words (h : InsideZero ρ z₀ F) (hs : Sm ρ) (w : List (Site d)) :
    InsideZero ρ z₀ (fun i ↦ word w (F i)) := by
  filter_upwards [h.eventually_nhds] with z hz hp i
  apply Waves.word_vanish
  filter_upwards [hz,continuousAt_const.eventually_lt hs.continuous.continuousAt hp]
    with y hy hu
  exact hy hu i

theorem InsideZero.closed (h : InsideZero ρ z₀ F) (hf : Mild W z₀ F)
    (hr : Divide.Regular ρ z₀) (hs : Sm ρ) :
    ∀ᶠ z in 𝓝 z₀, ∀ i, ρ z = 0 → F i z = 0 := by
  filter_upwards [h.eventually_nhds,hf.smooth,hr.near hs] with z hz hf' hr' i hy
  apply tendsto_nhds_unique_of_frequently_eq (hf' i).continuousAt.tendsto tendsto_const_nhds
  exact ((positive_frequent hr' hy).and_eventually hz).mono fun _ hu ↦ hu.2 hu.1 i

theorem InsideZero.factor (h : InsideZero ρ z₀ F) (hf : Mild W z₀ F)
    (ht : Thin R₁) (hr : Divide.Regular ρ z₀) (hs : Sm ρ) (k : ℕ) :
    ∃ G, Mild W z₀ G ∧ ∀ᶠ z in 𝓝 z₀, ∀ i, F i z = ρ z ^ k * G i z := by
  induction k generalizing F with
  | zero => exact ⟨F,hf,Eventually.of_forall fun _ _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨G,hg,he⟩ := hf.split ht hr hs (h.closed hf hr hs)
    have hz : InsideZero ρ z₀ G := by
      filter_upwards [he,h] with z he hh hp i
      exact (mul_eq_zero.mp ((he i).trans (hh hp i))).resolve_left hp.ne'
    obtain ⟨U,hu,hh⟩ := ih hz hg
    refine ⟨U,hu,?_⟩
    filter_upwards [he,hh] with z he hh i
    rw [←he,hh,pow_succ',mul_assoc]

end Recovery

end RobustWave
