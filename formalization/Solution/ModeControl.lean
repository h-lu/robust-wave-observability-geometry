module

public import Solution.ModeAffine

/-! The rank and probability estimates apply to the manifold trial family on a hit, for an arbitrary background germ. -/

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
open Divide Optics Waves Lorentz.Repair
open scoped Classical
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {r : X → ℝ} {f : ℝ × X → ℝ} {A : MassLaw d X}
  {a b z : Site d} {ξ : Vec d} {u₀ : ℝ × X} {D : Beam d}
namespace Mode
open Measurement Scene
open Select (ColumnIndex)
variable {n : ℕ} {C : Scene B r f A} (D₀ : Mode d n) (P : C.Panel)
  {l h k m σ α : ℝ} {i : ColumnIndex d} {q : ℝ × X} {a₀ : Guide.Setup d}
  {W₁ W₂ : ℝ × X → ℝ}


open Select (cube reading Control)
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]
variable {P D₀} {E : Type*} {s₀ : Finset E} {Y : (E → ℝ) → ℝ × X → ℝ} {G : E → ℝ × X → ℝ}
  {K L : ℝ}

theorem Hit.scaled_model (hh : D₀.Hit P a₀ σ q) (i : ColumnIndex d) (ha : 0 < α)
    (hw : 0 < h) :
    ∃ b : ℝ, |b| ≤ a₀.k*(h/α) ∧
      ‖b • D₀.measure P (a₀.k^24)⁻¹ h⁻¹ (α • P.column D₀.flag i a₀ σ) q -
      Select.Screen.trim (D₀.axes P) (Select.Screen.model (P.G.pencil a₀.z a₀.k) i)‖ ≤
      2*(a₀.k^10)⁻¹ := by
  let b := P.G.gain D₀.flag i a₀
  refine ⟨b * (h/α),?_,?_⟩
  · rw [abs_mul,abs_of_pos (div_pos hw ha)]
    exact mul_le_mul_of_nonneg_right (hh.exposed.good.bound _ _) (by positivity)
  have hg : Local (d:=d) (P.column D₀.flag i a₀ σ) q :=
    Local.of_reg hh.exposed.reg
  rw [D₀.scale hh.outer hg,D₀.param,D₀.param,show b * (h/α) * (α*h⁻¹) = b by field_simp]
  exact hh.model i

theorem Hit.matching (hh : D₀.Hit P a₀ σ q) (ha : 0 < α) (hw : 0 < h)
    (hc : ∀ i, ∃ j ∈ s₀, G j = α • P.column D₀.flag i a₀ σ) :
    Select.Screen.Matches (D₀.axes P) (P.G.pencil a₀.z a₀.k)
      (Select.synth fun j : s₀ ↦ D₀.measure P (a₀.k^24)⁻¹ h⁻¹ (G j) q)
      (a₀.k*(h/α)) (2*(a₀.k^10)⁻¹) := by
  have hk' : 0 < a₀.k := by linarith only [hh.exposed.good.high]
  refine Select.Screen.match_single (t:=s₀)
    (G:=fun j ↦ D₀.measure P (a₀.k^24)⁻¹ h⁻¹ (G j) q)
    rfl rfl (by positivity) (by positivity) hh.exposed.good.accurate ?_
  intro i
  obtain ⟨j,hj,hg⟩ := hc i
  refine ⟨j,hj,?_⟩
  rw [hg]; exact hh.scaled_model i ha hw

theorem Hit.control (hh : D₀.Hit P a₀ σ q) (ha : 0 < α) (hw : 0 < h)
    (hg : ∀ i ∈ s₀, Local (d:=d) (G i) q) (hy : Local (d:=d) (Y 0) q)
    (he : ∀ u, Y u =ᶠ[𝓝 q] Y 0 + ∑ i ∈ s₀, u i • G i)
    (hc : ∀ i, ∃ j ∈ s₀, G j = α • P.column D₀.flag i a₀ σ)
    (hk : 0 ≤ K) (hb : ∀ u ∈ cube E, ‖D₀.measure P (a₀.k^24)⁻¹ h⁻¹ (Y u) q‖ ≤ K)
    (hs : (s₀.card:ℝ) ≤ L)
    (hp : Select.Screen.price K (a₀.k^10*(h/α)) ≤ L) :
    Control L (fun u ↦ reading (D₀.measure P (a₀.k^24)⁻¹ h⁻¹ (Y u) q)) := by
  let M := a₀.k*(h/α)
  have hk' : 0 < a₀.k := by linarith [hh.exposed.good.high]
  have hm : 0 ≤ M := by unfold M; positivity
  have hu : Select.Screen.price K
      (Select.Screen.charge d (Guide.aperture a₀.k) * M) ≤ L := by
    apply le_trans _ hp
    unfold Select.Screen.price
    have hl : Select.Screen.charge d (Guide.aperture a₀.k) * M ≤ a₀.k^10*(h/α) :=
      (mul_le_mul_of_nonneg_right hh.exposed.good.price hm).trans_eq (by unfold M; ring)
    linarith only [hl]
  refine Select.Screen.control (E:=D₀.axes P) (C:=P.G.pencil a₀.z a₀.k)
    (G:=fun j ↦ D₀.measure P (a₀.k^24)⁻¹ h⁻¹ (G j) q)
    (P:=fun u ↦ D₀.measure P (a₀.k^24)⁻¹ h⁻¹ (Y u) q)
    (s:=2*(a₀.k^10)⁻¹) (M:=M) (t:=s₀) (K:=K) ?_ hk hb (fun u ↦ D₀.affine (Y:=Y) (l:=(a₀.k^24)⁻¹) (h:=h⁻¹) hh.outer hg hy u (he u)) hs hu
  exact hh.matching ha hw hc

end Mode

end Rays

end RobustWave
