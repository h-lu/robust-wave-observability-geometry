module

public import Solution.ShellBounds

/-! One localization inequality, valid for either observation norm. In the displacement case no wall term is admitted. -/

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

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w : ℝ × X → Vec n} {A : Potential X n}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
namespace Lorentz
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

local notation "μ" => slab B.vol b
local notation "ν" => slab B.area b

variable {F E₀ G₀ A₀ : Set (ℝ × X)}
  {C : Contact B b E₀ F z}

variable {χ : SmoothBumpFunction (Iₛ d) z}

namespace EdgeWeight
variable (P : EdgeWeight C χ) (R : WallControl C G₀ χ)

theorem local_displacement (hB : Admissible B) (hb : -b ≤ b) (hg : MeasurableSet G₀)
    (hR : R.R = 0) {L : ℝ} (hL : ∀ x ∈ J b ×ˢ B.D, C.φ x ≤ L) :
    ∀ᶠ s in atTop, ∀ a, Reg d a → (∀ t, ∀ x ∈ frontier B.D, a (t,x) = 0) →
      k C * gain B b s C.φ (cut χ a) false ≤ 48*N B b s C.φ (cut χ (box B a)) +
        (40000+12*k C)*s^8*shell B b s P.θ a false := by
  obtain ⟨T⟩ := temporal (χ := χ) (b := b) fun x hx ↦ C.time x (R.supp hx)
  filter_upwards [P.commutator T hB,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (C.K/C.c),
    T.estimates hB hb P.reg,rate_bound hB b C.pos.reg,fixed_bound hB b (dt_reg χ.contMDiff).continuous]
    with s h hs hk he hl ht
  intro a ha hw
  have hk' : C.K ≤ C.c*s := by rw [mul_comm]; exact (div_le_iff₀ C.pos.cpos).mp hk
  have hs' := zero_le_one.trans hs
  have hv := T.v_reg (s^2) ha
  have hy := T.Y_reg (s^2) hB ha
  have hp := R.local_bound hB hb hg hL hs' hk' hv (T.v_wall _ hw)
  rw [hR,mul_zero,zero_mul,add_zero] at hp
  obtain ⟨h₁,h₂,h₃⟩ := he a ha hw
  have h₄ := (T.inverseN hB C.pos.reg ha hs).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (P.dtN hB hv hs' ht) (by norm_num)))
  have h₅ := (T.cut_source hB hb C.pos.reg ha hs hl).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (P.dtN hB hy hs' ht) (by norm_num)))
  have h₆ := (h _ hv).trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left h₅ (by norm_num)) le_rfl) le_rfl)
  have hu := N_nonneg B b s P.θ a
  have ho := N_nonneg B b s P.θ (box B a)
  simp only [gain,shell,Bool.false_eq_true,ite_false,add_zero]
  exact displacement_arith hs (k_pos C).le (add_nonneg hu ho) h₄ hp h₆ h₂
    (h₁.trans (by linarith only [ho])) h₃

def loss (R : WallControl C G₀ χ) := 40000 + 12*k C + 2*R.R

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem loss_pos (R : WallControl C G₀ χ) : 0 < loss R := by
  unfold loss
  linarith [k_pos C,R.nonneg]

theorem local_estimate (hB : Admissible B) (hb : -b ≤ b) (hg : MeasurableSet G₀)
    {en : Bool} (hen : en = false → G₀ = ∅)
    {L : ℝ} (hL : ∀ x ∈ J b ×ˢ B.D, C.φ x ≤ L) :
    ∀ᶠ s in atTop, ∀ a, Reg d a → (∀ t, ∀ x ∈ frontier B.D, a (t,x) = 0) →
      k C * gain B b s C.φ (cut χ a) en ≤ 48*N B b s C.φ (cut χ (box B a)) +
        loss R*s^8*(shell B b s P.θ a en + Real.exp (2*L*s)*wallMass B b G₀ a) := by
  have hk := k_pos C
  have hr := R.nonneg
  cases en
  · filter_upwards [P.local_displacement R hB hb hg (R.empty (hen rfl)) hL] with s hs
    intro a ha hw
    have hu : 0 ≤ shell B b s P.θ a false := add_nonneg
      (add_nonneg (N_nonneg _ _ _ _ _) le_rfl) (N_nonneg _ _ _ _ _)
    refine (hs a ha hw).trans (add_le_add le_rfl ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (show 0 ≤ 2*R.R by positivity)) (by positivity))
      (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (wallMass_nonneg _ _ _ _))) hu
      (mul_nonneg (loss_pos R).le (by positivity))
  · filter_upwards [P.local_energy R hB hb hg hL] with s hs
    intro a ha hw
    have hu : 0 ≤ shell B b s P.θ a true := add_nonneg
      (add_nonneg (N_nonneg _ _ _ _ _) (D_nonneg _ _ _ _ _)) (N_nonneg _ _ _ _ _)
    refine (hs a ha hw).trans ?_
    rw [add_assoc,mul_add (loss R*s^8)]
    refine add_le_add le_rfl (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hu)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (mul_nonneg (Real.exp_pos _).le (wallMass_nonneg _ _ _ _))))
    all_goals unfold loss; linarith
end EdgeWeight
end Lorentz

end RobustWave
