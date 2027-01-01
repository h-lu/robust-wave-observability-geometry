module

public import Solution.TrialReadout

/-! Lower bounds use the actual norm price, including the case of infinite cost. Green traces are produced before the energy estimate is tested. -/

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

theorem le_log_price {a : ℝ} {E : ℝ → Prop}
    (h : ∀ C, 0 ≤ C → E C → Real.exp a ≤ C) :
    (a : EReal) ≤ ENNReal.log (price E) := by
  have hl : ENNReal.ofReal (Real.exp a) ≤ price E := by
    apply le_sInf
    rintro _ ⟨C,⟨hC,hE⟩,rfl⟩
    exact ENNReal.ofReal_le_ofReal (h C hC hE)
  simpa only [ENNReal.log_ofReal_of_pos (Real.exp_pos a),Real.log_exp] using
    ENNReal.log_le_log hl

omit [TopologicalSpace X] [MeasurableSpace X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem le_logWorst {a : ℝ} {S : Set (ℝ × X → ℝ)} {V : ℝ × X → ℝ}
    {cost : (ℝ × X → ℝ) → ℝ≥0∞}
    (hV : V ∈ S) (h : (a : EReal) ≤ ENNReal.log (cost V)) :
    (a : EReal) ≤ logWorst S cost := h.trans (le_sSup (mem_image_of_mem _ hV))

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] [SecondCountableTopology X] [BorelSpace X] in
theorem initial_le_xNorm (B : Body d X) (w : ℝ × X → Vec n)
    (v : ℝ → (X → Vec n) → ℝ) (t : ℝ) : l2 B.vol (fun x ↦ w (t,x)) ≤ xNorm B w v t :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

namespace Traj
variable {f : Traj hB n}

theorem OffWindow.price (ho : f.OffWindow b W₀) (G₀ : Set (ℝ × X))
    (hV : InBall B b M A) (hb : 0 < b) (hM : 0 ≤ M) {a : ℝ}
    (ha : Real.exp a * (trialScale hB b M n * l2 μ (residual B A f.field)) <
      l2 B.vol (fun x ↦ f.field (-b,x))) :
    (a : EReal) ≤ ENNReal.log (price (XEstimate B b W₀ A)) ∧
    (a : EReal) ≤ ENNReal.log (price (EEstimate B b W₀ G₀ A)) := by
  obtain ⟨u,p,g,k,hu,hk,he,hh⟩ := ho.exact_wave G₀ hV hb hM
  have hl := (mul_le_mul_of_nonneg_left hh (Real.exp_pos a).le).trans_lt
    (ha.trans_eq he.symm)
  have hi := initial_le_xNorm B u (pair B p) (-b)
  have hn := energyReadout_nonneg B b W₀ G₀ u p g k
  constructor
  · apply le_log_price
    intro C _ hc
    by_contra! hlt
    have he' := (hc u _ (hu.weak hB.volumeFacts)).trans
      (mul_le_mul (le_of_lt hlt) (energyReadout_displacement B b W₀ G₀ u p g k)
        (l2_nonneg _ _) (Real.exp_pos _).le)
    exact hl.not_ge (hi.trans he')
  apply le_log_price
  intro C _ hc
  by_contra! hlt
  exact hl.not_ge (hi.trans ((hu.xNorm_le_eNorm hB.volumeFacts
    (show -b ∈ J b from ⟨le_rfl,by linarith⟩)).trans
    ((hc u p g k hu hk).trans (mul_le_mul_of_nonneg_right hlt.le hn))))
end Traj

end RobustWave
