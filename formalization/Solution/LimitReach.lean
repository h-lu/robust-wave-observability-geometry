module

public import Solution.EndpointLimit

/-! Vanishing of the limiting path on every compact subset of the propagated open set, via the already established quantitative estimate for weak waves. -/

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

open Lorentz

def domain (hB : Admissible B) (b : ℝ) (O : Set X) :=
  readings hB b false (J b ×ˢ O) ∅

theorem Run.on_good (R : Run hB b M n) {C : ℝ}
    (h : ∀ f : Traj hB n, mass B b false f.field W ≤
      Real.exp (C*t)*cost B b false (J b ×ˢ O) ∅ M f.field +
        Real.exp (-t)*mass B b false f.field univ) :
    R.pay W ^2 ≤ Real.exp (C*t) * R.pay (J b ×ˢ O)^2 + Real.exp (-t) * R.pay univ ^2 := by
  obtain ⟨v,hw,_⟩ := R.realized
  obtain ⟨f,hf,hg⟩ := limit_weak hB R.ball R.hM hw
  exact le_of_tendsto_of_tendsto' (hf W)
    (((hg (J b ×ˢ O)).const_mul _).add ((hf univ).const_mul _)) (fun j ↦ h (f j))

namespace Limit
variable (E₀ : Limit hB b M O n)

theorem zero_good (h : (domain hB b O).Good W) : l2 ((slab B.vol b).restrict W) E₀.rep = 0 := by
  obtain ⟨C,hC,hh⟩ := h
  let p (V : Set (ℝ × X)) := l2 ((slab B.vol b).restrict V) E₀.rep
  have h₁ (t : ℝ) (ht : 1 ≤ t) (hm : M^2 ≤ t^3) :
      p W ^2 ≤ Real.exp (-t) * p univ ^2 := by
    have he := le_of_tendsto_of_tendsto' ((E₀.limit_pay W).pow 2)
      (((E₀.obs.pow 2).const_mul (Real.exp (C*t))).add
        (((E₀.limit_pay univ).pow 2).const_mul (Real.exp (-t))))
      (fun j ↦ (E₀.seq j).on_good (fun f ↦ hh t ht M (E₀.seq j).hM hm ⟨n,f⟩))
    simpa [p] using he
  have h₂ : p W ^2 ≤ 0 := by
    have hg := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (p univ ^ 2)
    rw [zero_mul] at hg
    apply ge_of_tendsto hg
    filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (M^2)] with t ht ht'
    exact h₁ _ ht (ht'.trans (le_self_pow₀ ht (by norm_num)))
  exact sq_eq_zero_iff.mp (le_antisymm h₂ (sq_nonneg _))

theorem zero_compact (hc : IsCompact W) (hw : W ⊆ (domain hB b O).reached) :
    E₀.rep =ᵐ[(slab B.vol b).restrict W] 0 :=
  (l2_eq_zero_iff (E₀.path.1.restrict W)).mp (E₀.zero_good ((domain hB b O).compact hc hw))

end Limit

end Endpoint

end RobustWave
