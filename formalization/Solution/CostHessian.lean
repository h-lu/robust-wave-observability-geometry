module

public import Solution.JointJet

/-! The full paired Hessian is the action Hessian plus the one measured along the time profile. -/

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


theorem spatial_join (v w : Vec d) (l : ℝ) :
    spatial d (joined l v w) = (l • v,w) := rfl
theorem temporal_join (v w : Vec d) (l : ℝ) :
    temporal d (joined l v w) = (l,1) := by
  change ((l • (1:ℝ)),1) = _
  simp

theorem spatial_cor (B : Body d X) (p : X) (j : Joint d) (l : ℝ) (v w : Vec d) :
    spatial d (cor B p j l v w) = Flight.acc B p (spatial d j) (l • v,w) (l • v,w) := by
  change (l^2 • gamma B p j.1.2 v v,gamma B p j.2.2 w w) =
    (gamma B p j.1.2 (l • v) (l • v),gamma B p j.2.2 w w)
  rw [gamma_scale,smul_smul,sq]

theorem temporal_cor (B : Body d X) (p : X) (j : Joint d) (l : ℝ) (v w : Vec d) :
    temporal d (cor B p j l v w) = 0 := by
  change (l^2 • (0:ℝ),(0:ℝ)) = _
  simp

namespace Flight
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem ValidPair.together (h : A.ValidPair (spatial d j)) (ht : SmAt τ (temporal d j))
    (l : ℝ) (v w : Vec d) :
    PairValue B p j (fderiv ℝ (Rays.together A.action τ) j)
      (fderiv ℝ (fderiv ℝ (Rays.together A.action τ)) j) l v w =
    A.second (spatial d j) (l • v,w) (l • v,w) +
      fderiv ℝ (fderiv ℝ τ) (temporal d j) (l,1) (l,1) := by
  rw [PairValue,together_second (h.close.reg hB) ht, together_df (h.close.reg hB) ht,
    spatial_join,temporal_join,spatial_cor,temporal_cor,map_zero,add_zero,
    ←h.hessian hB]
  unfold acc
  abel

theorem Regular.action_value (h : A.Regular (spatial d j)) (ht : SmAt τ (temporal d j))
    (l : ℝ) (v w : Vec d) :
    PairValue B p j (fderiv ℝ (together A.action τ) j)
      (fderiv ℝ (fderiv ℝ (together A.action τ)) j) l v w =
    A.len (spatial d j) * A.lengthHess (spatial d j) (l • v,w) (l • v,w) +
      (A.fy (spatial d j) w - l*A.fx (spatial d j) v)^2 +
      fderiv ℝ (fderiv ℝ τ) (temporal d j) (l,1) (l,1) := by
  rw [h.1.together hB ht,h.hessian hB,h.df hB]
  dsimp only
  rw [map_smul,smul_eq_mul]
  ring

end Flight

end Rays

end RobustWave
