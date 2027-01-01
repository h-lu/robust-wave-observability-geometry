module

public import Solution.CriticalData

/-! Exact rescaling in energy space at a fixed real potential and essential bound, with no assumption on selected representatives. -/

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

variable {a r D : ℝ} {O : Set X} {W : Set (ℝ × X)} {G : ℝ → Lp (Vec n) 2 B.vol}

namespace Endpoint

section
variable {G₀ : Type*} [NormedAddCommGroup G₀] [NormedSpace ℝ G₀]
theorem past_scale (g : ℝ → G₀) (a b t : ℝ) :
    past b (a • g) t = a • past b g t := by
  simp only [past,Pi.smul_apply,integral_smul]
end

theorem weak_scale (h : WeakSystem hB b U Z F) (a : ℝ) :
    WeakSystem hB b (a • U) (a • Z) (a • F) := by
  refine ⟨h.pos.const_smul a,h.vel.const_smul a,h.source.const_smul a,?_,?_⟩
  · intro t ht
    rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,map_smul,h.first t ht,past_scale]
  intro t ht
  simp only [past_scale,Pi.smul_apply,← smul_sub,map_smul]
  rw [← h.second t ht]

theorem energy_scale (h : EnergySystem hB b Y P F) (a : ℝ) :
    EnergySystem hB b (a • Y) (a • P) (a • F) := by
  refine ⟨h.pos.const_smul a,h.vel.const_smul a,?_⟩
  convert! weak_scale h.weak a using 1 <;> ext1 r <;> simp

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem act_scale (h : Acts B b A U F) (a : ℝ) :
    Acts B b A (a • U) (a • F) := by
  filter_upwards [h] with t ht
  filter_upwards [ht,Lp.coeFn_smul a (U t),Lp.coeFn_smul a (F t)] with x hx hu hf
  rw [Pi.smul_apply,Pi.smul_apply,hu,hf,Pi.smul_apply,Pi.smul_apply,map_smul]
  exact congrArg (a • ·) hx

theorem size_scale (u : Lp (Vec n) 2 B.vol) (z : H₀ hB n) (a : ℝ) :
    stateSize (a • u) (a • z) = |a| * stateSize u z := by
  rw [stateSize,stateSize,norm_smul,norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,
    ← mul_add,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (abs_nonneg a)]

namespace Run
variable (R : Run hB b M n)

def scale (a : ℝ) : Run hB b M n :=
  ⟨R.hb,R.hM,R.V,R.ball,a • R.Y,a • R.P,a • R.F,energy_scale R.sys a,by
    convert! act_scale R.act a using 1
    ext1
    simp⟩

theorem scale_pos (a t : ℝ) : (R.scale a).U t = a • R.U t := by simp [scale,U]
theorem scale_vel (a t : ℝ) : (R.scale a).Z t = a • R.Z t := by simp [scale,Z]
theorem scale_size (a t : ℝ) : (R.scale a).size t = |a| * R.size t := by
  rw [size,size,scale_pos,scale_vel,size_scale]

theorem scale_pay_le (a : ℝ) (W : Set (ℝ × X)) : (R.scale a).pay W ≤ |a| * R.pay W := by
  have he (t) (ht : t ∈ J b) :
      (fun x ↦ (a • R.w) (t,x)) =ᵐ[B.vol] (R.scale a).U t := by
    rw [R.scale_pos]
    filter_upwards [R.repr t ht,Lp.coeFn_smul a (R.U t)] with x hx hx'
    simp only [Pi.smul_apply,hx',hx]
  have hw : PathL2 B.vol b (a • R.w) :=
    ⟨R.path.1.const_smul a,(R.scale a).U,(R.scale a).wave.pos,he⟩
  have hh := (R.scale a).path.region_bound (W₀ := W) hw hB.volumeFacts R.start_time.2
    (le_refl (0:ℝ)) (R.scale a).repr he (fun _ _ ↦ (dist_self _).le)
  rw [zero_mul,zero_add,l2_smul (R.path.1.restrict W)] at hh
  exact hh

end Run

end Endpoint

end RobustWave
