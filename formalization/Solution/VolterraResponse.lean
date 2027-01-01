module

public import Solution.VolterraBound
public import Solution.EnergyReconstruction

/-! A weighted estimate on the physical displacement response in L². No smoothness of the signed source is imposed. -/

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

theorem EnergySystem.response {D : ℝ} (h : EnergySystem hB b Y P F) (hy : Y (-b) = 0)
    (hp : P (-b) = 0) (hD : 0 ≤ D)
    (hf : ∀ᵐ r ∂timeVol b, ‖F r‖ ≤ M * (weight M r * D)) (ht : t ∈ J b) :
    ‖T (Y t)‖ ≤ weight M t * D / 2 := by
  obtain ⟨Q⟩ := modes_nonempty hB n
  let e (t : ℝ) := energyPower 0 (Y t) (P t)
  have hc : ContinuousOn e (J b) :=
    ((h.pos.norm.pow 2).add (continuousOn_const.mul (h.weak.pos.norm.pow 2))).add (h.vel.norm.pow 2)
  have he := Q.energyPower_sum (by norm_num : (1:ℝ)^2 = 1+0)
  have hn (t : ℝ) : ‖T (Y t)‖^2 ≤ e t := by
    simpa only [add_zero,one_mul] using (energyPower_bound (M := 0) le_rfl (Y t) (P t)).2
  refine le_of_sq_le_sq ((hn t).trans (volterra_bound hc ?_ ht))
    (div_nonneg (mul_nonneg (weight_pos _ _).le hD) (by norm_num))
  intro s hs
  have h₀ : e (-b) = 0 := by simp [e,energyPower,hy,hp]
  have hi : IntervalIntegrable (fun r ↦ 9*e r + 2*(M*(weight M r*D))^2) volume (-b) s := by
    have hw := weight_cont M
    have hh : ContinuousOn (fun r ↦ 9*e r + 2*(M*(weight M r*D))^2) (J b) := by fun_prop
    exact (hh.mono (J_sub (J_start hs) hs)).intervalIntegrable
  have hh : |e s - e (-b)| ≤ ∫ r in (-b)..s, 9*e r + 2*(M*(weight M r*D))^2 := by
    refine family_balance (Q.energy_modal h.weak) (fun r _ ↦ he (Y r) (P r))
      (J_start hs) hs hs.1 hi ?_
    filter_upwards [hf] with r hr
    obtain ⟨q,hq,hq'⟩ := forced_power (by norm_num : (1:ℝ)^2 = 1+0)
      (x := T (Y r)) (v := F r) (R := M * (weight M r * D))
      (by simpa using hr) Q.b (by simpa using hn r : (1:ℝ)^2 * ‖T (Y r)‖^2 ≤ e r)
    simpa only [mul_one] using forced_sum (μ := 1) (a := fun _ ↦ 1) le_rfl Q.ge_one
      (fun _ ↦ ⟨zero_le_one,le_rfl⟩) (he (Y r) (P r)) hq hq' (sq_nonneg _)
  rw [h₀,sub_zero] at hh
  exact (le_abs_self _).trans hh

end RobustWave
