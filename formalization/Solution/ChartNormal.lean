module

public import Solution.ChartChoice

/-! The normal derivative forced by the residual identity at each charted boundary point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass.Plan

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
open Lorentz.Repair Real Select
open scoped Classical
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Reg" => ContMDiff Iₛ Iᵣ ∞
variable {p₀ : Fuel} {b₀ η s t : ℝ} {L : ChartBlock B r}
  {C : Pencil (d+1)} {φ : X → ℝ} {O I : Set X} {q₀ q₁ : ℝ × X}
variable {P₀ : Plan B r}
open Packet
variable {ι : Type*} {R₁ : Scale ι} {W : Weight R₁} {Z : Track (d+1) X W}
  {F G : Family ι X} {p₁ : ι → Fuel} {c : Bool}
  {u₁ : ι → ℝ} {e₁ : ℤ}
variable [T2Space X]
open Measurement Waves
variable {n j m : ℕ} {M : Mode (d+1) n} {D₀ : P₀.Collection p₀}
  {A : Compass B r} {v₀ : ℕ → ℝ}
local notation "cₐ" => chartAt (Vec (d+1)) A.p
local notation "cₗ" => chartAt (Vec (d+1)) L.guide.p
variable {D : ∀ i, P₀.Collection (p₁ i)} {v₁ : ι → ℕ → ℝ}
  {Y : ι → ℝ × X} {H : ι → Site n} {T : ι → Site (d+1)}
  {α : ι → ℕ}


section
omit [IsManifold Iₘ ∞ X] [T2Space X]

theorem aligned (hq : q₀.2 ∈ L.K) :
    ∀ᶠ y in 𝓝 (coordinates L q₀), L.guide.U.aligned y := by
  filter_upwards [continuousAt_snd.eventually (L.valid hq).2] with z hz
  exact ⟨hz.profile.target,hz.aligned,hz.axis⟩

theorem gradients (hq : q₀.2 ∈ L.K) (he : r q₀.2 = 0) :
    diff L.guide.U.normal (localField L.guide.p (fixed r)) (coordinates L q₀) = -1 ∧
      L.guide.U.face.first (localField L.guide.p (fixed r)) (coordinates L q₀) = 0 := by
  let z := coordinates L q₀
  have hv := (L.valid hq).2.atPoint
  have hh : localField L.guide.p (fixed r) =ᶠ[𝓝 z] fixed L.guide.R :=
    hv.profile.eq.symm.comp_tendsto (continuousAt_snd (p:=z))
  rw [(diff_congr _ hh).eq_of_nhds,(L.guide.U.face.first_congr hh).eq_of_nhds]
  have hd (w : Rays.Site (d+1)) : δ w (fixed L.guide.R) z = δ w.2 L.guide.R z.2 := by
    have h := (hv.profile.reg.differentiable (by simp) z.2).hasFDerivAt.comp z
      (hasFDerivAt_id (𝕜:=ℝ) z).snd
    rw [δ,show fderiv ℝ (fixed L.guide.R) z = _ from h.fderiv]
    rfl
  have hw := hv.wall ((factor_eq hq).trans he)
  refine ⟨(hd _).trans hw.2,slots fun i ↦ ?_⟩
  rw [L.guide.U.face.first_eq,map_zero,Measurement.diff,hd]
  cases i with
  | none =>
    change fderiv ℝ L.guide.R z.2 (L.guide.U.F z.2 (L.guide.U.axis.axes 0)) = _
    rw [map_zero,map_zero,map_zero]
  | some i => exact hw.1.flat.self_of_nhds ((factor_eq hq).trans he) i

end

theorem normal {w v : ℝ × X → ℝ} (hq : q₀.2 ∈ L.K) (he : r q₀.2 = 0)
    (hw : Local (d:=d+1) w q₀) :
    diff L.guide.U.normal (localField L.guide.p w) (coordinates L q₀) =
      (1/2:ℝ) * (w q₀ * Lorentz.box B (fixed r) q₀ - defect B (fixed r * w) v q₀) := by
  have hr : Local (d:=d+1) (fixed r) q₀ := Local.of_reg L.guide.factor.fixed_reg
  obtain ⟨ht,hg⟩ := gradients hq he
  have hf : fixed r q₀ = 0 := he
  unfold coordinates at ht hg ⊢
  rw [defect,Pi.sub_apply,Pi.mul_apply,Pi.mul_apply,hr.mul_wave hw,hf,
    L.guide.U.restrict hr hw (L.valid hq).1 (aligned hq).self_of_nhds,ht,hg]
  simp [Select.form]

end Recovery.Compass.Plan

end RobustWave
