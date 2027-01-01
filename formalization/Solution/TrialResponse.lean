module

public import Solution.PathBound

/-! Exact trajectories with the same initial data as a smooth approximation. The perturbation is the spacetime L² residual of the wave operator with the chosen potential. -/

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

local notation "μ" => slab B.vol b
local notation "ν" => slab B.area b
open Traj
variable {Y' : ℝ → H₀ hB n} {P' F' R : ℝ → Lp (Vec n) 2 B.vol}
    {g : ℝ × X → ℝ} {k : ℝ × X → Vec n} {W₀ G₀ : Set (ℝ × X)}

def residual (B : Body d X) (A : Potential X n) (w : ℝ × X → Vec n) :=
  (fun z ↦ A z (w z)) - (fun z ↦ -waveOp B w z)

def wallScale (hB : Admissible B) (b M : ℝ) (n : ℕ) :=
  ‖normalOp hB b n‖ * (M * errScale b M * rootDuration b + 1)

theorem wallScale_nonneg (hB : Admissible B) (b : ℝ) (hM : 0 ≤ M) (n : ℕ) :
    0 ≤ wallScale hB b M n := by
  have := errScale_pos b M
  have := rootDuration_nonneg b
  unfold wallScale
  positivity

theorem InBall.residual_mem (hV : InBall B b M A) (f : Traj hB n) :
    MemLp (residual B A f.field) 2 μ :=
  (hV.memLp_mul (hB.cont_path f.reg.continuous b).1).sub
    (hB.cont_path (hB.waveOp_reg f.reg).continuous.neg b).1

namespace Traj
variable (f : Traj hB n)

theorem residual_source (hV : InBall B b M A) (hb : -b ≤ b) (hM : 0 ≤ M) :
    ∃ Q : ℝ → L, MemLp Q 2 𝕞 ∧ Acts B b A (T ∘ f.Y) Q ∧
      l2 𝕞 (Q - f.source) = l2 μ (residual B A f.field) := by
  have := hB.volumeFacts.finite
  obtain ⟨Q,hq⟩ := hV.acts hB hb hM (f.system b).weak.pos
  refine ⟨Q,Lp.memLp _,hq,(section_norm (hV.residual_mem f)
    ((Lp.memLp Q).sub (memLp_time f.source_cont b)).aestronglyMeasurable ?_).2⟩
  filter_upwards [hq] with t ht
  have he : (fun x ↦ A (t,x) (f.field (t,x))) =ᵐ[B.vol] Q t := by
    rw [Function.comp_apply,f.Y_val] at ht
    filter_upwards [ht,f.U_ae t] with x hx hy
    rw [← hy,hx]
  exact (he.sub (f.source_ae t).symm).trans (Lp.coeFn_sub _ _).symm

theorem response (hV : InBall B b M A) (hb : 0 < b) (hM : 0 ≤ M) :
    let D := l2 μ (residual B A f.field)
    ∃ Y P F, ∃ h : EnergySystem hB b Y P F, Acts B b A (T ∘ Y) F ∧
      Y (-b) = f.Y (-b) ∧ P (-b) = f.P (-b) ∧
      (∀ t ∈ J b, dist (Y t) (f.Y t) ≤ errScale b M * D ∧
        dist (P t) (f.P t) ≤ errScale b M * D) ∧
      dist (normalOp hB b n h.record) (wallMap hB b n f) ≤ wallScale hB b M n * D := by
  have hb' : -b ≤ b := by linarith
  obtain ⟨Y,P,F,h,hy,hp,hA⟩ := hV.energy_system hB hb' hM (f.Y (-b)) (f.P (-b))
  obtain ⟨Q,hq,hQ,he⟩ := f.residual_source hV hb' hM
  let d := h.sub (f.system b)
  have hd : ∀ᵐ t ∂𝕞, ‖(F - f.source) t - (Q - f.source) t‖ ≤ M * ‖T ((Y - f.Y) t)‖ := by
    simpa only [Pi.sub_apply,map_sub,sub_sub_sub_cancel_right,Function.comp_apply] using
      (hA.sub hQ).bound hV hB.volumeFacts.finite hM
  have h₁ : (Y-f.Y) (-b) = 0 := sub_eq_zero.mpr hy
  have h₂ : (P-f.P) (-b) = 0 := sub_eq_zero.mpr hp
  have hr := hq.sub (memLp_time f.source_cont b)
  refine ⟨Y,P,F,h,hA,hy,hp,fun t ht ↦ ?_,?_⟩
  · rw [dist_eq_norm,dist_eq_norm,← he]
    exact d.error_at h₁ h₂ hM hr hd ht
  have hf : (f.system b).record = data hB b n f := rfl
  rw [dist_eq_norm,← f.normalOp_smooth hb,← map_sub,← hf,← h.record_sub,
    wallScale,mul_assoc,← he]
  exact d.error_wall h₁ h₂ hM hr hd
end Traj

end RobustWave
