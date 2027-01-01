module

public import Solution.PotentialAction
public import Solution.WeightedFixedPoint

/-! Retarded evolution for every admissible real matrix field by a weighted Volterra fixed point. The initial time is the actual left endpoint. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {hB : Admissible B} {b s t M : ℝ} {w q : ℝ × X → Vec n}
    {A : Potential X n} {v : ℝ → (X → Vec n) → ℝ}
    {U P F : ℝ → Lp (Vec n) 2 B.vol} {Z Y : ℝ → H₀ hB n}
local notation "L" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
local notation "H" => H₀ hB n
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)
open Core

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)

open Traj

theorem InBall.energy_system (hV : InBall B b M A) (hB : Admissible B)
    (hb : -b ≤ b) (hM : 0 ≤ M) (y : H₀ hB n) (p : L) :
    ∃ (Y : ℝ → H₀ hB n) (P F : ℝ → L), EnergySystem hB b Y P F ∧
      Y (-b) = y ∧ P (-b) = p ∧ Acts B b A (H₀.value hB n ∘ Y) F := by
  let R (U W : ℝ → L) :=
    ∃ (Y : ℝ → H₀ hB n) (P F : ℝ → L), EnergySystem hB b Y P F ∧
      Y (-b) = y ∧ P (-b) = p ∧ Acts B b A U F ∧ W = H₀.value hB n ∘ Y
  have h₁ (U) (hu : ContinuousOn U (J b)) : ∃ W, ContinuousOn W (J b) ∧ R U W := by
    obtain ⟨F,hF⟩ := hV.acts hB hb hM hu
    let i : CauchyData hB b n := (y,p,F)
    have hs := solve i
    exact ⟨_,hs.weak.pos,_,_,_,hs,congrArg Prod.fst (evolve_initial hb i),
      congrArg Prod.snd (evolve_initial hb i),hF,rfl⟩
  have h₂ (U V W Z) (hu : R U W) (hv : R V Z) (D : ℝ) (hD : 0 ≤ D)
      (hh : ∀ t ∈ J b, dist (U t) (V t) ≤ weight M t * D) :
      ∀ t ∈ J b, dist (W t) (Z t) ≤ weight M t * D / 2 := by
    obtain ⟨Y,P,F,hf,hy,hp,ha,rfl⟩ := hu
    obtain ⟨X',Q,G,hg,hx,hq,hc,rfl⟩ := hv
    have hd := (ha.sub hc).bound hV hB.volumeFacts.finite hM
    intro t ht
    rw [dist_eq_norm,Function.comp_apply,Function.comp_apply,← map_sub]
    refine (hf.sub hg).response (by simp [hy,hx]) (by simp [hp,hq]) hD ?_ ht
    filter_upwards [hd,ae_restrict_mem measurableSet_Icc] with r hr hr'
    exact hr.trans (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm,Pi.sub_apply] using hh r hr') hM)
  obtain ⟨U,W,⟨Y,P,F,hf,hy,hp,ha,rfl⟩,he⟩ := weighted_fixed_point hb h₁ h₂
  refine ⟨Y,P,F,hf,hy,hp,?_⟩
  filter_upwards [ha,ae_restrict_mem measurableSet_Icc] with t ht ht'
  rwa [← he ht']

theorem InBall.energy_exists (hV : InBall B b M A) (hB : Admissible B)
    (hb : 0 < b) (hM : 0 ≤ M) (y : H₀ hB n) (v₀ : L) :
    ∃ (u p : ℝ × X → Vec n) (g : ℝ × X → ℝ) (h : ℝ × X → Vec n),
      Energy B b A u p g ∧ NormalTrace B b A u p h ∧
      (fun x ↦ u (-b,x)) =ᵐ[B.vol] H₀.value hB n y ∧
      (fun x ↦ p (-b,x)) =ᵐ[B.vol] v₀ ∧
      eNorm B u p g (-b) = Real.sqrt (‖y‖^2 + ‖v₀‖^2) := by
  have h₀ : -b ∈ J b := ⟨le_rfl,by linarith⟩
  obtain ⟨Y,P,F,hf,rfl,rfl,ha⟩ := hV.energy_system hB h₀.2 hM y v₀
  obtain ⟨u,p,g,hu,ht,he⟩ := hf.energy hb hV ha
  exact ⟨u,p,g,_,hu,ht,(he _ h₀).1,(he _ h₀).2.1,(he _ h₀).2.2.2⟩

end RobustWave
