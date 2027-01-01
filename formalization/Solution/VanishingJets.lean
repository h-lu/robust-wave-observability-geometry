module

public import Solution.IntrinsicDecay
public import Solution.FilteredWave

/-! All directional derivatives vanishing at the evaluation points give rapid jets. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Covariant

open Lorentz.Repair Rays.Waves Packet
open Function (update)
open ContinuousMultilinearMap
variable {d n k : ℕ}
local notation "E" => ℝ × Vec d
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "slot" => Lorentz.Repair.entry
local notation "ML" n:max => MultilinearMap (RingHom.id ℝ) (fun _ : Fin n ↦ E) ℝ
local notation "CT" n:max => ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) ℝ
variable {s t : ℝ} {v w : Fin n → ℝ × Vec d} {z u : ℝ × Vec d}
  {A H : (Fin n → ℝ × Vec d) → ℝ} {F : ℝ × Vec d → (Fin n → ℝ × Vec d) → ℝ}
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X] [MeasurableSpace X]
  {B : Body d X} {p q : X} {f : ℝ × X → ℝ} {x y : Vec d}
local notation "Iₑ" => 𝓘(ℝ, Vec d)
local notation "cₚ" => chartAt (Vec d) p
local notation "cₛ" => chartAt (Vec d) q
variable [IsManifold 𝓘(ℝ, Vec d) ∞ X]
variable {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d (Vec d) W} {Z : Track d X W}
  {Y : Family ι X} {G : Family ι (Vec d)} {v₁ : ι → ℝ}

theorem at_flat (hreg : T.smooth G)
    (hz : ∀ᶠ i in R.l, ∀ w : List (ℝ × Vec d), word w (G i) (T.atPt i) = 0) :
    Jets T 0 true G := by
  have ha (w) : Grade W 0 true (T.get fun i ↦ word w (G i)) :=
    (Jets.zero T 0 true).value.congr (hz.mono fun _ hi ↦ (hi w).symm)
  have hh (m : ℕ) (w : List (ℝ × Vec d)) :
      Through T 0 true (fun i ↦ word w (G i)) m := by
    induction m generalizing w with
    | zero => exact ha w
    | succ m ih => exact ⟨ha w, fun v ↦ ih (v::w)⟩
  exact fun m ↦ ⟨hreg, hh m []⟩

end Covariant

end RobustWave
