module

public import Solution.JetOfSignal

/-! The accelerations on the closed body follow from the defect and its first normal derivative. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer Rays Rays.Divide
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X]
  {hB : Admissible B} {p q : X}
local notation "V" => Vec (d+1)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Nice" => ContMDiff Iₘ Iᵣ ∞
local notation "cₚ" => chartAt (Vec (d+1)) p
variable {f g u v R : Vec (d+1) → ℝ} {x y z : Vec (d+1)} {a b r : X → ℝ}
  {P : Model (d+1)} {k : ℕ}
open Lorentz.Repair Measurement
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Reg" => ContMDiff Iₛ Iᵣ ∞
variable {a₁ b₁ u₁ : ℝ × X → ℝ} {t l N : ℝ} {m : ℕ} {L : Directions (d+1) m}
  {F : Measurement.Frame (d+1) m} {ρ : Vec (d+1) → ℝ}


def Equation (B : Body (d+1) X) (N : ℝ) (a b : ℝ × X → ℝ) :=
  ∀ z : ℝ × X, z.2 ∈ B.D → Lorentz.Repair.defect B a (fun _ ↦ N^2+1) z = b z

omit [IsManifold Iₘ ∞ X] in
theorem Equation.value (he : Equation B N a₁ u₁) (ha : Reg a₁)
    (hP : MatchesAt B p P y) (hy : (cₚ).symm y ∈ B.D) (t : ℝ) :
    page p u₁ t y = -P.op (page p a₁ t) y - (page p (dt (dt a₁)) t y + N^2 * page p a₁ t y) := by
  have ho := hP.2 _ (space_reg ha t)
  have hh := he (t,(cₚ).symm y) hy
  change lap B (cutTime a₁ t) ((cₚ).symm y) - page p (dt (dt a₁)) t y -
    (N^2+1) * page p a₁ t y = page p u₁ t y at hh
  change P.op (page p a₁ t) y = page p a₁ t y - lap B (cutTime a₁ t) ((cₚ).symm y) at ho
  linarith only [hh,ho]

omit [IsManifold Iₘ ∞ X] in
theorem Agrees.delta (hh : Agrees B p y f g) (hB : Admissible B)
    (hy : (cₚ).symm y ∈ B.D) (hf : SmAt f y) (hg : SmAt g y) (v : V) : δ v f y = δ v g y := by
  let D : Directions (d+1) 1 := ⟨fun _ _ ↦ v,fun _ ↦ contDiff_const⟩
  exact (hh.act D 0).eval hB hy
    ((D.reg1 (hf.of_le (by simp)) 0).continuousAt)
    ((D.reg1 (hg.of_le (by simp)) 0).continuousAt)

theorem Equation.normal (he : Equation B N a₁ u₁) (hB : Admissible B)
    (ha : Reg a₁) (hb : Reg b₁) (hu : Reg u₁) (heq : fixed r * b₁ = a₁)
    (hP : ∀ᶠ z in 𝓝 y, MatchesAt B p P z) (hy : (cₚ).symm y ∈ B.D)
    (hR : ProfileAt r p y R) (hz : R y = 0) (n : V) (hn : δ n R y = -1) (t : ℝ) :
    page p (dt (dt b₁)) t y =
      δ n (P.op (page p a₁ t)) y - N^2 * page p b₁ t y + δ n (page p u₁ t) y := by
  have h₂ : fixed r * dt (dt b₁) = dt (dt a₁) := by
    rw [←dt_factor r (dt_reg hb),←dt_factor r hb,heq]
  obtain ⟨f,hf,hf'⟩ := Waves.extend_germ
    (hR.near.mono fun _ hw ↦ page_reg ha hw.target t)
  obtain ⟨g,hg,hg'⟩ := Waves.extend_germ
    (hR.near.mono fun _ hw ↦ page_reg hb hw.target t)
  obtain ⟨w,hw,hw'⟩ := Waves.extend_germ
    (hR.near.mono fun _ hw ↦ page_reg (dt_reg (dt_reg hb)) hw.target t)
  have hr := hR.reg
  have hl : Agrees B p y (page p u₁ t)
      (0 - P.op f - (R*w - (-(N^2)) • (R*g))) := by
    apply Agrees.of_interior hR.target
    filter_upwards [hP,P.op_germ hf',page_factor hR t h₂,page_factor hR t heq,hg',hw'] with
      z hp ho h₂' he' hg'' hw'' hi
    rw [he.value ha hp (interior_subset hi) t,←ho,←h₂',←he']
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,Pi.mul_apply,hg'',hw'']
    ring
  have hs := hl.delta hB hy (page_reg hu hR.target t)
    ((less (less contDiff_const (P.op_reg hf))
      (less (times hr hw) (scale (times hr hg) _))).contDiffAt) n
  have h0 : Sm (0 : V → ℝ) := contDiff_const
  rw [δ_sub (less h0 (P.op_reg hf)) (less (times hr hw) (scale (times hr hg) _)),
    δ_sub h0 (P.op_reg hf),δ_sub (times hr hw) (scale (times hr hg) _),
    δ_scale (times hr hg),δ_mul hr hw,δ_mul hr hg] at hs
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hz,hn,
    show δ n 0 y = 0 by simp [δ],(δ_germ (P.op_germ hf') n).eq_of_nhds,hg'.eq_of_nhds,
    hw'.eq_of_nhds] at hs
  linarith only [hs]

end Recovery

end RobustWave
