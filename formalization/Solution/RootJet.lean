module

public import Solution.RootGerm

/-! Implicit differentiation retains the metric connection and the favorable sign on the spatial Hessian. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p : X} {x y u v w : Vec d} {s t : ℝ}
variable {z : Site d} {j : Joint d} {l : Cov d} {q : Jet d}
  {a : Data d} {ρ : Vec d → ℝ} {b C : ℝ} {S F : Set (ℝ × X)}
  {U V : Set (Site d)} {H : TwoForm (Site d)} {G : TwoForm (Joint d)}

variable {r : ℝ × X} {g : X → X × ℝ} {M : ℝ → Set ((ℝ × X) × (ℝ × X) × ℝ × X)}
    {K L R T : Set (ℝ × X)}
open WallChart

variable {Φ : (ℝ × X) × (ℝ × X) → ℝ} {i : (ℝ × X) × (ℝ × X)}
    {φ : Joint d → ℝ}

open Profile
variable {τ : TimeCost} {A : Flight B p x} {e θ : ℝ} {m : X → ℝ} {L₀ : X × X → ℝ}
    {J₀ : Joint d → ℝ} {P : Grid B} {η : ℝ}

variable {I : Set ℝ} {H₀ : Tile B} {a₁ : ℝ} {r₀ : X}
variable {up : Prop} {y₀ : ℝ × X} {t₀ : ℝ}
variable {h : ℝ} {α : (ℝ × X) × Vec d} {y₁ : ℝ × X}
    {E : Set (ℝ × X)} {f : Site d → ℝ} {ξ : ℝ} {D : Set X}

variable {a₀ : Spot d X}

variable {a' k : Vec d →L[ℝ] ℝ} {n : Vec d} {d₀ : Vec d → ℝ}
   {H' : TwoForm (Site d)} {f₀ : Site d → ℝ} {V₀ : Vec d → Vec d}
   {l₀ : Cov d} {z' : Site d}

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {F₁ F₂ : ℝ × X → ℝ} {A₁ A₂ : Finset (ℝ × X → ℝ)} {C₀ : Set (ℝ × X)}
variable {lo hi : ℝ} {x₀ x₁ : X}
  {D₀ D₁ D₂ : X → ℝ} {Q₀ Q₁ : Finset (X → ℝ)}


theorem TimeRoot.on_graph (h : TimeRoot f t x ρ) :
    f ∘ rootMap ρ =ᶠ[𝓝 x] fun _ ↦ 0 := h.regular.mono fun _ hy ↦ hy.2

theorem TimeRoot.diff (h : TimeRoot f t x ρ) (hf : SmAt f (t,x)) (v : Vec d) :
    fderiv ℝ f (t,x) (0,v) = -fderiv ℝ f (t,x) (1,0) * fderiv ℝ ρ x v := by
  have h₁ : DifferentiableAt ℝ f (rootMap ρ x) := by
    rw [rootMap,h.value]
    exact hf.differentiableAt (by simp)
  have hr := h.regular.self_of_nhds.1
  have h₂ : SmAt (rootMap ρ) x := hr.prodMk contDiffAt_id
  have he := DFunLike.congr_fun (h.on_graph.fderiv_eq (𝕜:=ℝ)) v
  rw [fderiv_comp x h₁ (h₂.differentiableAt (by simp)),ContinuousLinearMap.comp_apply,
    rootMap_df hr,fderiv_const_apply,zero_apply] at he
  rw [show (fderiv ℝ ρ x v,v) = (0,v) + fderiv ℝ ρ x v • ((1:ℝ),(0:Vec d)) by simp,
    rootMap,h.value,map_add,map_smul,smul_eq_mul] at he
  linarith

theorem TimeRoot.second (h : TimeRoot f t x ρ) (hf : SmAt f (t,x))
    (hv : fderiv ℝ ρ x v = 1) :
    fderiv ℝ (fderiv ℝ f) (t,x) (nullV v) (nullV v) =
      -fderiv ℝ f (t,x) (1,0) * fderiv ℝ (fderiv ℝ ρ) x v v := by
  have h₁ : ContDiffAt ℝ 2 f (rootMap ρ x) := by
    rw [rootMap,h.value]
    exact hf.of_le (by simp)
  have hr := h.regular.self_of_nhds.1
  have h₂ : ContDiffAt ℝ 2 (rootMap ρ) x := (hr.prodMk contDiffAt_id).of_le (by simp)
  have he := c2_chain h₁ h₂ v v
  have hg : (fun y ↦ fderiv ℝ (f ∘ rootMap ρ) y v) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [h.on_graph.fderiv (𝕜:=ℝ)] with y hy
    rw [hy,fderiv_const_apply,zero_apply]
  rw [hg.fderiv_eq,fderiv_const_apply,zero_apply,
    rootMap_df hr,hv,c2_second h₁,rootMap_second (h.regular.mono fun _ hy ↦ hy.1),
    rootMap,h.value] at he
  rw [show ∀ a : ℝ, (a,(0:Vec d)) = a • ((1:ℝ),(0:Vec d)) by intros; simp,
    map_smul,smul_eq_mul] at he
  unfold nullV
  linarith

theorem TimeRoot.valueAt (h : TimeRoot f t x ρ) (hf : SmAt f (t,x))
    (hv : fderiv ℝ ρ x v = 1) (B : Body d X) (p : X) :
    TestValue B p x (fderiv ℝ f (t,x)) (fderiv ℝ (fderiv ℝ f) (t,x)) v =
      -fderiv ℝ f (t,x) (1,0) * spaceHess B p x ρ v v := by
  rw [TestValue,h.second hf hv,kick,h.diff hf,spaceHess,mul_sub]

end Rays

end RobustWave
