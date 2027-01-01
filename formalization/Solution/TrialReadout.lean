module

public import Solution.TrialResponse

/-! Comparing both observations with the residual of a Dirichlet trajectory supported off the volume experiment whose wall trace is zero. -/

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

def trialScale (hB : Admissible B) (b M : ℝ) (n : ℕ) :=
  3 * errScale b M * rootDuration b + wallScale hB b M n

theorem trialScale_nonneg (hB : Admissible B) (b : ℝ) (hM : 0 ≤ M) (n : ℕ) :
    0 ≤ trialScale hB b M n := by
  have := errScale_pos b M
  have := rootDuration_nonneg b
  have := wallScale_nonneg hB b hM n
  unfold trialScale
  positivity

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] [SecondCountableTopology X] [BorelSpace X] in
theorem energyReadout_displacement (B : Body d X) (b : ℝ) (W₀ G₀ : Set (ℝ × X))
    (w q : ℝ × X → Vec n) (g : ℝ × X → ℝ) (k : ℝ × X → Vec n) :
    l2 ((slab B.vol b).restrict W₀) w ≤ energyReadout B b W₀ G₀ w q g k :=
  le_add_of_le_of_nonneg (Real.le_sqrt_of_sq_le
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))))
    (l2_nonneg _ _)

namespace Traj

structure OffWindow (f : Traj hB n) (b : ℝ) (W₀ : Set (ℝ × X)) : Prop where
  disp : l2 ((slab B.vol b).restrict W₀) f.field = 0
  vel : l2 ((slab B.vol b).restrict W₀) (dt f.field) = 0
  grad : l2 ((slab B.vol b).restrict W₀) (gradLength B f.field) = 0
  trace : wallMap hB b n f = 0

variable {f : Traj hB n}

set_option maxHeartbeats 640000 in
theorem OffWindow.exact_wave (ho : f.OffWindow b W₀) (G₀ : Set (ℝ × X))
    (hV : InBall B b M A) (hb : 0 < b) (hM : 0 ≤ M) :
    ∃ u p g k, Energy B b A u p g ∧ NormalTrace B b A u p k ∧
      l2 B.vol (fun x ↦ u (-b,x)) = l2 B.vol (fun x ↦ f.field (-b,x)) ∧
      energyReadout B b W₀ G₀ u p g k ≤ trialScale hB b M n * l2 μ (residual B A f.field) := by
  obtain ⟨Y,P,F,h,ha,hy,_,he,hn⟩ := f.response hV hb hM
  obtain ⟨u,p,g,hu,hk,hh⟩ := h.energy hb hV ha
  have h₀ : -b ∈ J b := ⟨le_rfl,by linarith⟩
  refine ⟨u,p,g,_,hu,hk,?_,?_⟩
  · rw [l2_norm_of_rep (hh _ h₀).1,hy,f.Y_val,l2_norm_of_rep (f.U_ae (-b)).symm]
  let D := l2 μ (residual B A f.field)
  let d₀ := errScale b M * D
  have hd : 0 ≤ d₀ := mul_nonneg (errScale_pos b M).le (l2_nonneg _ _)
  have h1 := hu.1.1.region_bound (W₀ := W₀) (hB.cont_path f.reg.continuous b)
    hB.volumeFacts h₀.2 hd (fun t ht ↦ (hh _ ht).1)
    (K := H₀.value hB n ∘ f.Y) (fun t _ ↦ by
      rw [Function.comp_apply,f.Y_val]; exact (f.U_ae t).symm)
    (fun t ht ↦ ((H₀.value_lip hB n).dist_le_mul _ _).trans (by simpa using (he t ht).1))
  have h2 := hu.2.1.region_bound (W₀ := W₀) (hB.cont_path (dt_reg f.reg).continuous b)
    hB.volumeFacts h₀.2 hd (fun t ht ↦ (hh _ ht).2.1) (fun t _ ↦ (f.P_ae t).symm)
    (fun t ht ↦ (he t ht).2)
  have h3 := hu.1.2.1.region_bound (W₀ := W₀)
    (hB.cont_path (hB.gradLength_continuous f.reg) b)
    hB.volumeFacts h₀.2 hd (fun t ht ↦ (hh _ ht).2.2.1)
    (K := H₀.len hB n ∘ f.Y) (fun t _ ↦ by
      rw [Function.comp_apply,Traj.Y,H₀.len_embed]; exact (atTime hB n t f).len_ae.symm)
    (fun t ht ↦ ((H₀.len_lip hB n).dist_le_mul _ _).trans (by simpa using (he t ht).1))
  rw [ho.disp,add_zero] at h1
  rw [ho.vel,add_zero] at h2
  rw [ho.grad,add_zero] at h3
  rw [ho.trace,dist_zero_right] at hn
  have hw := (l2_mono (Measure.restrict_le_self (s := G₀)) hk.1)
  rw [l2_norm_of_rep (p := normalOp hB b n h.record) (Filter.EventuallyEq.refl _ _)] at hw
  have hr : 0 ≤ d₀ * rootDuration b := mul_nonneg hd (rootDuration_nonneg _)
  unfold energyReadout
  dsimp only
  refine (add_le_add (b := 3*(d₀ * rootDuration b)) ?_ (hw.trans hn)).trans_eq ?_
  · refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    linarith only [pow_le_pow_left₀ (l2_nonneg _ _) h1 2,pow_le_pow_left₀ (l2_nonneg _ _) h2 2,
      pow_le_pow_left₀ (l2_nonneg _ _) h3 2,sq_nonneg (d₀ * rootDuration b)]
  unfold d₀ D trialScale
  ring

end Traj

end RobustWave
