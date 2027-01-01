module

public import Solution.FirstLevelLimit

/-! Smooth time roots, with uniqueness on the full neighborhood in the ambient chart. -/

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


def rootMap (ρ : Vec d → ℝ) (y : Vec d) := (ρ y,y)

structure TimeRoot (f : Site d → ℝ) (t : ℝ) (x : Vec d) (ρ : Vec d → ℝ) : Prop where
  value : ρ x = t
  regular : ∀ᶠ y in 𝓝 x, SmAt ρ y ∧ f (ρ y,y)=0
  unique : ∀ᶠ z in 𝓝 (t,x), f z = 0 → ρ z.2=z.1

theorem time_root (hf : ∀ᶠ z in 𝓝 (t,x), SmAt f z) (hz : f (t,x) = 0)
    (ht : fderiv ℝ f (t,x) (1,0) < 0) : ∃ ρ, TimeRoot f t x ρ := by
  let S := ContinuousLinearEquiv.prodComm ℝ (Vec d) ℝ
  have hr : ∀ᶠ z in 𝓝 (x,t), SmAt (f ∘ S) z := by
    filter_upwards [(S.continuous.continuousAt (x:=(x,t))).eventually hf] with z hz
    exact hz.comp z S.contDiff.contDiffAt
  have hd : Function.Bijective (fun v ↦ fderiv ℝ (f ∘ S) (x,t) (0,v)) := by
    have hd (v : ℝ) : fderiv ℝ (f ∘ S) (x,t) (0,v) = v * fderiv ℝ f (t,x) (1,0) := by
      have h' : DifferentiableAt ℝ f (S (x,t)) := hf.self_of_nhds.differentiableAt (by simp)
      rw [fderiv_comp (x,t) h' S.differentiableAt,S.fderiv]
      change fderiv ℝ f (t,x) (v,0) = _
      rw [show (v,(0:Vec d))=v • ((1:ℝ),(0:Vec d)) by simp,map_smul,smul_eq_mul]
    simp_rw [hd]
    exact ⟨fun _ _ he ↦ mul_right_cancel₀ ht.ne he,fun v ↦ ⟨_,div_mul_cancel₀ v ht.ne⟩⟩
  obtain ⟨ρ,hρ,he,hu⟩ := implicit_branch hr hd
  refine ⟨ρ,hρ,he.mono (fun y hy ↦ ⟨hy.1,hy.2.trans hz⟩),?_⟩
  filter_upwards [(continuous_swap.continuousAt (x:=(t,x))).eventually hu] with z hh
  exact fun h ↦ hh (h.trans hz.symm)

theorem rootMap_df (hs : SmAt ρ x) (v : Vec d) :
    fderiv ℝ (rootMap ρ) x v = (fderiv ℝ ρ x v,v) :=
  DFunLike.congr_fun (((hs.differentiableAt (by simp)).hasFDerivAt).prodMk
    (hasFDerivAt_id x)).fderiv _

theorem rootMap_second (hs : ∀ᶠ y in 𝓝 x, SmAt ρ y) (v : Vec d) :
    fderiv ℝ (fun y ↦ fderiv ℝ (rootMap ρ) y v) x v =
      (fderiv ℝ (fderiv ℝ ρ) x v v,0) := by
  have he : (fun y ↦ fderiv ℝ (rootMap ρ) y v) =ᶠ[𝓝 x]
      (fun y ↦ (fderiv ℝ ρ y v,v)) := hs.mono fun _ hy ↦ rootMap_df hy _
  rw [he.fderiv_eq]
  exact DFunLike.congr_fun ((c2_direction (hs.self_of_nhds.of_le (by simp)) v).prodMk
    (hasFDerivAt_const v x)).fderiv _

end Rays

end RobustWave
