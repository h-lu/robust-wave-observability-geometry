module

public import Solution.ShiftedForms
public import Solution.EnergyPower

/-! Control of every weak and energy solution in both directions. The constants in the estimates depend on the essential bound and the time difference, independently of the number of components. -/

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

variable {μ : ℝ}

theorem WavePath.weak_growth (h : WavePath hB b A w U Z F M)
    (D : Modes hB n) (hM : 0 ≤ M) (hμ : μ^2 = 1 + M) (hp : 0 < μ)
    (hs : s ∈ J b) (ht : t ∈ J b) :
    D.weakPower hM (U t) (Z t) ≤ D.weakPower hM (U s) (Z s) *
      Real.exp (5*μ*|t-s|) := by
  have hc : ContinuousOn (fun r ↦ D.weakPower hM (U r) (Z r)) (J b) :=
    (continuousOn_const.mul (h.pos.norm.pow 2)).add
      (h.vel.inner ((D.a.diagonal (D.weakDiagonal hM)).continuous.comp_continuousOn h.vel))
  refine family_growth hp D.ge_one (D.weight_mem hM) (D.weak_modal h.toWeakSystem) hc
    (fun _ _ ↦ D.weakPower_sum hM hμ _ _) ?_ hs ht
  filter_upwards [h.bound] with r hr
  exact shifted_power hμ hr D.b (hμ.symm ▸ (D.weakPower_bound hM _ _).2)

theorem WavePath.energy_growth (h : WavePath hB b A w (T ∘ Y) ((T).adjoint ∘ P) F M)
    (hY : ContinuousOn Y (J b)) (hP : ContinuousOn P (J b))
    (D : Modes hB n) (hM : 0 ≤ M) (hμ : μ^2 = 1 + M) (hp : 0 < μ)
    (hs : s ∈ J b) (ht : t ∈ J b) :
    energyPower M (Y t) (P t) ≤ energyPower M (Y s) (P s) * Real.exp (5*μ*|t-s|) := by
  have hc : ContinuousOn (fun r ↦ energyPower M (Y r) (P r)) (J b) :=
    ((hY.norm.pow 2).add (continuousOn_const.mul (h.pos.norm.pow 2))).add (hP.norm.pow 2)
  refine family_growth hp D.ge_one (a := fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one,le_rfl⟩)
    (D.energy_modal h.toWeakSystem) hc (fun _ _ ↦ D.energyPower_sum hμ _ _) ?_ hs ht
  filter_upwards [h.bound] with r hr
  exact shifted_power hμ hr D.b (hμ.symm ▸ (energyPower_bound hM (Y r) (P r)).2)

theorem power_to_growth {a b c d K : ℝ} (hb : 0 ≤ b)
    (hp : 0 < μ) (hK : 0 ≤ K) (h₁ : a^2 ≤ c) (h₂ : d ≤ μ^2 * b^2)
    (h : c ≤ d * Real.exp K) : a ≤ μ * Real.exp K * b := by
  refine le_of_sq_le_sq (h₁.trans (h.trans ?_)) (by positivity)
  rw [mul_pow,mul_pow,mul_right_comm _ (Real.exp K ^ 2)]
  exact mul_le_mul h₂ (le_self_pow₀ (Real.one_le_exp_iff.mpr hK) (by norm_num))
    (Real.exp_pos _).le (by positivity)

theorem Weak.growth (h : Weak B b A w v) (hB : Admissible B)
    (hV : InBall B b M A) (hM : 0 ≤ M)
    (hμ : μ^2 = 1 + M) (hp : 0 < μ) (hs : s ∈ J b) (ht : t ∈ J b) :
    xNorm B w v t ≤ μ * Real.exp (5*μ*|t-s|) * xNorm B w v s := by
  obtain ⟨D⟩ := modes_nonempty hB n
  obtain ⟨U,Z,F,hp',he⟩ := h.hilbert hB hV hM
  have h₁ := (D.weakPower_bound hM (U t) (Z t)).1.1
  have h₂ := (D.weakPower_bound hM (U s) (Z s)).1.2
  rw [(he t ht).2,(he s hs).2]
  refine power_to_growth (Real.sqrt_nonneg _) hp (by positivity) ?_ ?_
    (hp'.weak_growth D hM hμ hp hs ht)
  · rwa [Real.sq_sqrt (by positivity)]
  rwa [Real.sq_sqrt (by positivity),hμ]

theorem Energy.growth {p : ℝ × X → Vec n} {g : ℝ × X → ℝ}
    (h : Energy B b A w p g) (hB : Admissible B)
    (hV : InBall B b M A) (hM : 0 ≤ M)
    (hμ : μ^2 = 1 + M) (hp : 0 < μ) (hs : s ∈ J b) (ht : t ∈ J b) :
    eNorm B w p g t ≤ μ * Real.exp (5*μ*|t-s|) * eNorm B w p g s := by
  obtain ⟨D⟩ := modes_nonempty hB n
  obtain ⟨Y,P,F,hY,hP,hp',he⟩ := h.hilbert hB hV hM
  have h₁ := (energyPower_bound hM (Y t) (P t)).1.1
  have h₂ := (energyPower_bound hM (Y s) (P s)).1.2
  rw [(he t ht).2,(he s hs).2]
  refine power_to_growth (Real.sqrt_nonneg _) hp (by positivity) ?_ ?_
    (hp'.energy_growth hY hP D hM hμ hp hs ht)
  · rwa [Real.sq_sqrt (by positivity)]
  rwa [Real.sq_sqrt (by positivity),hμ]

end RobustWave
