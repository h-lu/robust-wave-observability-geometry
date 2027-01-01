module

public import Solution.FanRay

/-! Data for the interior construction, with clearance in time, a fixed compact spatial set and a quantitative gain on a two-sided null segment. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace StarFront
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} 

structure Region (d : ℕ) where
  dim : 2 ≤ d
  b : ℝ
  time : 0 < b
  a : ℝ
  margin : 0 < a
  r : ℝ
  radius : 0 < r
  p : Vec d
  D : Set (Vec d)
  compact : IsCompact D
  h : Flat d → ℝ
  cont : Continuous h
  core : ∀ z : Flat d, ‖z.2-p‖ ≤ r → a < h z
  loc : ∀ z : Flat d, |z.1| ≤ b+a → 0 ≤ h z → z.2 ∈ D
  M : ℝ
  large : 1 ≤ M
  bound : ∀ z : Flat d, |z.1| ≤ b+a → z.2 ∈ D →
    ‖z‖ ≤ M ∧ |z.1| ≤ M ∧ ‖z.2-p‖ ≤ M ∧ h z ≤ M
  L : ℝ
  lipPos : 1 ≤ L
  lip : ∀ z : Flat d, ‖z‖ ≤ M+2 → ∀ y : Flat d, ‖y‖ ≤ M+2 →
    |h z - h y| ≤ L * dist z y
  α : ℝ
  gain : 0 < α
  τ : ℝ
  short : τ ∈ Ioc 0 1
  narrow : 8*L*τ ≤ a
  ray : ∀ z : Flat d, |z.1| ≤ b+a → 0 < h z → r/100 ≤ ‖z.2-p‖ →
    ∃ v : Vec d, ‖v‖ = 1 ∧ ∀ t : ℝ, |t| ≤ τ → h z + α*t^2 ≤ h (z+t • (1,v))

theorem region_exists {K O : Set (Vec d)} {b : ℝ}
    (hd : 2 ≤ d) (hK : IsCompact K) (hne : K.Nonempty) (hc : Convex ℝ K)
    (hO : IsOpen O) (hk : K ⊆ O) (hb : 0 < b) (hr : b ≤ radius K) :
    ∃ P : Region d, P.b = b ∧ P.D ⊆ O := by
  obtain ⟨F,r,hO',hp⟩ := deep_exists hK hne hc hO hk hb hr
  let D := cthickening (5*F.a) K
  have hD : IsCompact D := hK.cthickening
  let A := J (b+F.a) ×ˢ D
  have ha : IsCompact A := isCompact_Icc.prod hD
  obtain ⟨C,hC⟩ := ha.isBounded.exists_norm_le
  obtain ⟨E,hE⟩ := ha.exists_bound_of_continuousOn F.cont.continuousOn
  let M := max 1 (max (C+‖F.p‖) E)
  have hm : 1 ≤ M := le_max_left .. 
  obtain ⟨L,hL,hl⟩ := F.lip (M+2)
  let t := min 1 (min (F.a/(8*L)) (1/(12*F.c)))
  have hf := F.pos
  have hh := F.depth
  have lt : 0 < L := by linarith
  have hu : t ≤ F.a/(8*L) := (min_le_right ..).trans (min_le_left ..)
  refine ⟨⟨hd,b,hb,F.a,hf,r,hp.pos,F.p,D,hD,F.peak,F.cont,?_,?_,M,hm,?_,L,hL,hl,
    F.gainRate,F.gain_pos,t,⟨by unfold t; positivity,min_le_left ..⟩,?_,?_⟩,rfl,hO'⟩
  · intro z hz
    exact (hp.inner hz).trans_le (le_add_of_nonneg_left (abs_nonneg _))
  · intro z hz hz'
    apply F.localized hc hb hr
    unfold Fan.peak at hz'
    linarith
  · intro z hz hx
    have hmz : z ∈ A := ⟨abs_le.mp hz,hx⟩
    have hn : C+‖F.p‖ ≤ M := (le_max_left ..).trans (le_max_right ..)
    have hy : ‖z‖ ≤ M := (hC z hmz).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans hn)
    refine ⟨hy,by rw [←norm_eq_abs]; exact (norm_fst_le z).trans hy,?_,?_⟩
    · exact (norm_sub_le ..).trans ((add_le_add ((norm_snd_le z).trans (hC z hmz)) le_rfl).trans hn)
    · exact (le_abs_self _).trans ((hE z hmz).trans ((le_max_right ..).trans (le_max_right ..)))
  · rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hu
  · intro z hz hp' hx
    obtain ⟨v,hv,hq⟩ := hp.ray hd hx hz hp'
    exact ⟨v,hv,fun s h₁ ↦ hq s (h₁.trans ((min_le_right ..).trans (min_le_right ..)))⟩

end StarFront

end RobustWave
