module

public import Solution.SwitchLayer

/-! Order of selection of the scales. Choose the uniform bound for the sign change first, then an irrational cross pairing, then the ordinary layer constants and the fixed number of preliminary layers. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞

open Layer.Table
variable {a : Row} {L : Symbol} {w k l P s r ρ c M η A B K G : ℝ}
  {x y : Cyl} {p q : Tone} {u v : Cyl → ℝ}
variable {e μ R d : ℝ}

variable {U V Y Z m n t b X : ℝ}

variable {D k' K' : ℝ}


theorem Axes.choose (h : 0 < e) : ∃ s t, Axes s t ∧ Axes.gap s ≤ e := by
  let a := 1 + 2*(4+e⁻¹)
  obtain ⟨x,hx,hx',_⟩ := exists_irrational_btwn (lt_add_one a)
  have h1 : 4+e⁻¹ < (x-1)/2 := by unfold a at hx'; linarith
  have he := inv_pos.mpr h
  let u := √((x-1)/2)
  let v := √(1+u^2)
  have hu : u^2 = (x-1)/2 := Real.sq_sqrt (by linarith)
  have hv : v^2 = 1+u^2 := Real.sq_sqrt (by positivity)
  have h2 : 2 ≤ u := by nlinarith only [hu,h1,he,Real.sqrt_nonneg ((x-1)/2)]
  refine ⟨u,v,⟨h2,Real.sqrt_pos.mpr (by positivity),hv,?_⟩,?_⟩
  · rwa [hv,hu,show 1 + (x - 1)/2 + (x - 1)/2 = x by ring]
  · rw [gap,one_div]
    exact inv_le_of_inv_le₀ h (by linarith)

def baseCap (P r : ℝ) := max 4 (max (omega P) r⁻¹)
def fullCap (P r s : ℝ) := max (baseCap P r) (2*(Axes.limit s)^2)

structure Settings (P r η : ℝ) where
  hp : 0 < P
  hr : 0 < r
  ht : 0 < η
  s : ℝ
  t : ℝ
  axes : Axes s t
  crossM : ℝ
  crossR : ℝ
  crossing : Supplied Axes.nullSymbol (capacity (baseCap P r)) crossR crossM
  close : Axes.gap s ≤ crossR
  margin : (1+crossM)*Axes.gap s ≤ η
  ρ : ℝ
  M : ℝ
  rho : 0 < ρ
  cost : 0 < M
  ordinary : Supplied axes.symbol (capacity (fullCap P r s)) ρ M
  N : ℕ
  count : 0 < N
  fine : s/N ≤ 1
  ready : s/N ≤ ρ
  allowed : M*(s/N) ≤ η

theorem settings (hp : 0 < P) (hr : 0 < r) (ht : 0 < η) : Nonempty (Settings P r η) := by
  obtain ⟨b,U,hb,hu,hc⟩ := supplies Axes.nullSymbol (capacity (baseCap P r))
  obtain ⟨s,t,T,h⟩ := Axes.choose (lt_min hb (show 0 < η/(1+U) by positivity))
  obtain ⟨ρ,M,hρ,hM,ho⟩ := supplies T.symbol (capacity (fullCap P r s))
  have hs := T.s_pos
  obtain ⟨n,hn⟩ := exists_nat_gt (s + s/ρ + (M*s)/η)
  have h₁ : 0 < s/ρ := by positivity
  have h₂ : 0 < M*s/η := by positivity
  have h₃ : 0 < (n:ℝ) := by linarith
  have h₄ : s/ρ ≤ n := by linarith
  have h₅ : M*s/η ≤ n := by linarith
  obtain ⟨he,he'⟩ := le_min_iff.mp h
  refine ⟨⟨hp,hr,ht,s,t,T,U,b,hc,he,?_,ρ,M,hρ,hM,ho,n,by exact_mod_cast h₃,?_,?_,?_⟩⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 1+U)).mp he'
  · exact (div_le_one h₃).mpr (by linarith)
  · rw [div_le_iff₀ h₃,mul_comm]
    exact (div_le_iff₀ hρ).mp h₄
  · rw [← mul_div_assoc,div_le_iff₀ h₃,mul_comm η]
    exact (div_le_iff₀ ht).mp h₅

end Layers

end RobustWave
