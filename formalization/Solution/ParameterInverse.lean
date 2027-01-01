module

public import Solution.OpticalData

/-! Smooth inversion in one variable, including neighborhood identities with all parameters free. -/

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

variable {a a₀ c : Phase d} {z : View d} {ρ : Vec d → ℝ}
open scoped Classical
variable {l : Vec d →L[ℝ] ℝ} {σ : ℝ}


section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {b : E} {d₀ : F} {f g : E × F → F}

def rebase (f : E × F → F) (a : E × F) := (a.1,f a)

structure Undo (f : E × F → F) (b : E) (d₀ : F) (g : E × F → F) : Prop where
  right : ∀ᶠ a in 𝓝 (b,f (b,d₀)), SmAt g a ∧ f (a.1,g a) = a.2
  left : ∀ᶠ a in 𝓝 (b,d₀), SmAt f a ∧ g (a.1,f a) = a.2

theorem Undo.eq (hu : Undo f b d₀ g) : g (b,f (b,d₀)) = d₀ := hu.left.self_of_nhds.2

theorem undo_exists [CompleteSpace E] [CompleteSpace F]
    (hf : ∀ᶠ z in 𝓝 (b,d₀), SmAt f z)
    (hd : Function.Bijective (fun v ↦ fderiv ℝ f (b,d₀) (0,v))) :
    ∃ g : E × F → F, Undo f b d₀ g := by
  have hh : ∀ᶠ z in 𝓝 (b,d₀), SmAt (rebase f) z :=
    hf.mono fun _ hz ↦ contDiffAt_fst.prodMk hz
  have hi : Function.Bijective (fderiv ℝ (rebase f) (b,d₀)) := by
    have he := (hasFDerivAt_id (𝕜:=ℝ) (b,d₀)).fst.prodMk
      (hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    rw [show fderiv ℝ (rebase f) (b,d₀) = _ from he.fderiv]
    exact block_bijective hd
  obtain ⟨j,hj⟩ := inverse hh hi
  refine ⟨fun z ↦ (j z).2,?_,?_⟩
  · filter_upwards [hj.1] with z hz
    refine ⟨hz.1.snd,?_⟩
    have he := congr_arg Prod.fst hz.2
    change (j z).1 = z.1 at he
    rw [show (z.1,(j z).2)=j z from Prod.ext he.symm rfl]
    exact congr_arg Prod.snd hz.2
  filter_upwards [hf,hj.2] with z hz he
  exact ⟨hz,congr_arg Prod.snd he⟩

theorem Undo.reverse (hu : Undo f b d₀ g) : Undo g b (f (b,d₀)) f := by
  constructor
  · rw [hu.eq]
    exact hu.left
  exact hu.right

theorem Undo.near (hu : Undo f b d₀ g) : ∀ᶠ a in 𝓝 (b,d₀), Undo f a.1 a.2 g := by
  have ht : Tendsto (rebase f) (𝓝 (b,d₀)) (𝓝 (b,f (b,d₀))) :=
    continuousAt_fst.prodMk_nhds hu.left.self_of_nhds.1.continuousAt
  filter_upwards [ht.eventually hu.right.eventually_nhds,hu.left.eventually_nhds] with a h₁ h₂
  exact ⟨h₁,h₂⟩

theorem Undo.slice (hu : Undo f b d₀ g) : Reverses (fun y ↦ f (b,y)) d₀ (fun y ↦ g (b,y)) := by
  constructor
  · filter_upwards [(continuousAt_const.prodMk_nhds continuousAt_id).eventually hu.right] with y hy
    exact ⟨hy.1.comp y (f:=fun y ↦ (b,y)) (contDiffAt_const.prodMk contDiffAt_id),hy.2⟩
  exact ((continuousAt_const.prodMk_nhds continuousAt_id).eventually hu.left).mono fun _ hy ↦ hy.2

theorem slice_diff (hf : SmAt f (b,d₀)) (v : F) :
    fderiv ℝ (fun y ↦ f (b,y)) d₀ v = fderiv ℝ f (b,d₀) (0,v) :=
  DFunLike.congr_fun (((hf.differentiableAt (by simp)).hasFDerivAt.comp d₀
    ((hasFDerivAt_const b d₀).prodMk (hasFDerivAt_id _))).fderiv) v

end

end Rays

end RobustWave
