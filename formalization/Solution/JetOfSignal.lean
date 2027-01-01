module

public import Solution.SpatialMeter

/-! The scaled physical jet is the reading of its Cauchy signal with a single acceleration correction. -/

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


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [MeasurableSpace X] in
theorem signal_germ (ha : Reg a₁) (hy : y ∈ (cₚ).target) (t b : ℝ) :
    ∃ s : Signal (d+1), s.f =ᶠ[𝓝 y] page p a₁ t ∧
      s.g =ᶠ[𝓝 y] page p (dt a₁) t ∧ s.b = b := by
  obtain ⟨f,hf,he⟩ := Waves.extend_germ
    (((cₚ).open_target.eventually_mem hy).mono fun _ hu ↦ page_reg ha hu t)
  obtain ⟨g,hg,hg'⟩ := Waves.extend_germ
    (((cₚ).open_target.eventually_mem hy).mono fun _ hu ↦ page_reg (dt_reg ha) hu t)
  exact ⟨Signal.of hf hg b,he,hg',rfl⟩

omit [MeasurableSpace X] in
theorem Static.sensed (h : Static F L) (ha : Reg a₁) (hy : y ∈ (cₚ).target)
    {s : Signal (d+1)} (hf : s.f =ᶠ[𝓝 y] page p a₁ t)
    (hg : s.g =ᶠ[𝓝 y] page p (dt a₁) t)
    {S : Sensor L y E} {e : ℝ} (hl : l ≠ 0)
    (he : page p (dt (dt a₁)) t y = S.top s - N^2 * s.f y + e) :
    F.sample l (l⁻¹^2) (localField p a₁) (t,y) = S.read N l (s,e) := by
  have ha' : localField p a₁ (t,y) = s.f y := hf.eq_of_nhds.symm
  have hb : localField p (dt a₁) (t,y) = s.g y := hg.eq_of_nhds.symm
  have hc : localField p (dt (dt a₁)) (t,y) = _ := he
  have ht := h.time_eq (t:=t) ha hy
  apply jet_ext
  · rw [Frame.value,Sensor.val,ha']
  · intro i
    rw [Frame.grad,Sensor.grad,show l⁻¹^2*l=l⁻¹ by field_simp]
    cases i with
    | none => rw [ht.eq_of_nhds,hb];rfl
    | some i => rw [h.space_eq ha hy,←(L.act_germ hf i).eq_of_nhds];rfl
  intro i j
  rw [Frame.bend,Sensor.bend,show l⁻¹^2*l^2=1 by field_simp,one_mul]
  cases i with
  | none =>
    rw [(diff_congr _ ht).eq_of_nhds]
    cases j with
    | none => rw [(h.time_eq (t:=t) (dt_reg ha) hy).eq_of_nhds]; exact hc
    | some j => rw [h.space_eq (dt_reg ha) hy,←(L.act_germ hg j).eq_of_nhds];rfl
  | some i =>
    cases j with
    | none => rw [h.time_space ha hy,←(L.act_germ hg i).eq_of_nhds];rfl
    | some j => rw [h.space_space ha hy,←(L.act_germ (L.act_germ hf i) j).eq_of_nhds];rfl

end Recovery

end RobustWave
