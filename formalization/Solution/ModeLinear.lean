module

public import Solution.ModeRecovery

/-! Germwise linearity of the physical observations, including arbitrary locally finite coefficient families. -/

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


variable {P}
section
omit [TopologicalSpace X] [ChartedSpace (Vec d) X] [MeasurableSpace X]
theorem scale_field (α : ℝ) (w : ℝ × X → ℝ) :
    D₀.field r (α • w) = α • D₀.field r w := by
  unfold field; split
  · rfl
  rw [mul_smul_comm]

theorem add_field (w v : ℝ × X → ℝ) :
    D₀.field r (w+v) = D₀.field r w + D₀.field r v := by
  unfold field; split
  · rfl
  rw [mul_add]

end

variable [IsManifold (Iₑ d) ∞ X]
theorem represent (hq : q ∈ P.outer) (hw : Local (d:=d) W₁ q) :
    ∃ g : Site d → ℝ, Sm g ∧ g =ᶠ[𝓝 (coord C.p q)] localField C.p (D₀.field r W₁) := by
  apply Waves.extend_germ
  have ht := (decode_regular (z:=coord C.p q) (P.target hq.2)).continuousAt.tendsto
  rw [decode_coord hq.1] at ht
  filter_upwards [target_near (z:=coord C.p q) (P.target hq.2),
    ht.eventually (D₀.field_regular C.factor hw)] with z hz hy
  exact local_regular hz hy

theorem scale (hq : q ∈ P.outer) (hw : Local (d:=d) W₁ q) (α : ℝ) :
    D₀.measure P l h (α • W₁) q = α • D₀.measure P l h W₁ q := by
  obtain ⟨g,hg,he⟩ := D₀.represent hq hw
  unfold measure
  rw [scale_field]
  have hh : localField C.p (α • D₀.field r W₁) =ᶠ[𝓝 (coord C.p q)] α • g :=
    he.symm.mono fun _ h ↦ congrArg (α * ·) h
  rw [Frame.congr _ hh,Frame.scale _ hg,Frame.congr _ he]

omit [IsManifold (Iₑ d) ∞ X] in
theorem param (α : ℝ) : α • D₀.measure P l h W₁ q = D₀.measure P l (α*h) W₁ q :=
  Frame.param ..

theorem add (hq : q ∈ P.outer) (hw : Local (d:=d) W₁ q) (hv : Local (d:=d) W₂ q) :
    D₀.measure P l h (W₁+W₂) q = D₀.measure P l h W₁ q + D₀.measure P l h W₂ q := by
  obtain ⟨g,hg,he⟩ := D₀.represent hq hw
  obtain ⟨v,hv,hh⟩ := D₀.represent hq hv
  unfold measure
  rw [add_field,←Frame.congr _ he,←Frame.congr _ hh,←Frame.add _ hg hv]
  exact Frame.congr _ (he.add hh).symm

theorem congr (hq : q ∈ P.outer) (he : W₁ =ᶠ[𝓝 q] W₂) :
    D₀.measure P l h W₁ q = D₀.measure P l h W₂ q := by
  have ht := (decode_regular (z:=coord C.p q) (P.target hq.2)).continuousAt.tendsto
  rw [decode_coord hq.1] at ht
  apply Frame.congr
  filter_upwards [ht.eventually he] with z hz
  change D₀.field r W₁ (decode C.p z) = D₀.field r W₂ (decode C.p z)
  unfold field; split <;> simp [hz]

end Mode

end Rays

end RobustWave
