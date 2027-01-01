module

public import Solution.AnyBoundary

/-! A small positive multiple of the same global multiplier at both endpoints gives the two strict wall signs. -/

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


def wallPair (p : X) (m : X → ℝ) (j : Joint d) :=
  m ((chartAt (Vec d) p).symm j.1.2) + m ((chartAt (Vec d) p).symm j.2.2)

def adjusted (A : Flight B p x) (τ : TimeCost) (m : X → ℝ) (e : ℝ) :=
  vary e (together A.action τ) (wallPair (d:=d) p m)

variable [IsManifold (Iₑ d) ∞ X]

theorem Raises.smooth (h : Raises B m)
    (hx : j.1.2 ∈ (chartAt (Vec d) p).target) (hy : j.2.2 ∈ (chartAt (Vec d) p).target) :
    SmAt (wallPair p m) j := by
  let f := m ∘ (chartAt (Vec d) p).symm
  exact ((spatial_smooth h.regular hx).comp j (g:=f)
    (f:=fun a : Joint d ↦ a.1.2) contDiffAt_fst.snd).add
      ((spatial_smooth h.regular hy).comp j (g:=f)
        (f:=fun a : Joint d ↦ a.2.2) contDiffAt_snd.snd)

theorem Raises.df (h : Raises B m)
    (hx : j.1.2 ∈ (chartAt (Vec d) p).target) (hy : j.2.2 ∈ (chartAt (Vec d) p).target)
    (u : Joint d) :
    fderiv ℝ (wallPair p m) j u =
      fderiv ℝ (m ∘ (chartAt (Vec d) p).symm) j.1.2 u.1.2 +
      fderiv ℝ (m ∘ (chartAt (Vec d) p).symm) j.2.2 u.2.2 := by
  let f := m ∘ (chartAt (Vec d) p).symm
  let l := (ContinuousLinearMap.snd ℝ ℝ (Vec d)).comp
    (ContinuousLinearMap.fst ℝ (Site d) (Site d))
  let r := (ContinuousLinearMap.snd ℝ ℝ (Vec d)).comp
    (ContinuousLinearMap.snd ℝ (Site d) (Site d))
  exact ((along_linear l (f:=f) (x:=j) (spatial_smooth h.regular hx) u).add
    (along_linear r (f:=f) (x:=j) (spatial_smooth h.regular hy) u)).first

variable (hB : Admissible B)
include hB
theorem Flight.ValidPair.adjusted_reg (h : A.ValidPair (spatial d j))
    (ht : SmAt τ (temporal d j)) (hm : Raises B m) (e : ℝ) :
    SmAt (adjusted A τ m e) j :=
  vary_regular (together_reg (h.close.reg hB) ht)
    (hm.smooth h.close.sources.1 h.close.sources.2) _

theorem Flight.ValidPair.signs (h : A.ValidPair (spatial d j)) (hs : A.Stays (spatial d j))
    (ht : SmAt τ (temporal d j)) (hm : Raises B m) (he : 0 < e) :
    Outward B p j.1.2 (srcCov (fderiv ℝ (adjusted A τ m e) j)) ∧
    Outward B p j.2.2 (dstCov (fderiv ℝ (adjusted A τ m e) j)) := by
  have hx := h.close.sources.1
  have hy := h.close.sources.2
  have hh := vary_diff ((together_reg (h.close.reg hB) ht).differentiableAt (by simp))
    ((hm.smooth hx hy).differentiableAt (by simp)) e
  constructor
  · intro hw
    obtain ⟨ρ,hρ⟩ := boundary_at hB hx hw
    let u := unitOut B p ρ j.1.2
    refine ⟨ρ,hρ,?_⟩
    change 0 < fderiv ℝ (vary e _ _) j ((0,u),0)
    rw [hh,hm.df hx hy,together_df (h.close.reg hB) ht]
    change 0 < fderiv ℝ A.action _ (u,0) + fderiv ℝ τ _ 0 +
      e * (fderiv ℝ _ j.1.2 u + fderiv ℝ _ j.2.2 0)
    rw [map_zero,map_zero,add_zero,add_zero]
    refine add_pos_of_nonneg_of_pos ?_ (mul_pos he (hm.at_chart hB hρ))
    have hu : (u,(0:Vec d)) = (normalScale B p ρ j.1.2)⁻¹ •
        (chartGrad B p ρ j.1.2,(0:Vec d)) := by simp [u,unitOut]
    rw [hu,map_smul,smul_eq_mul]
    exact mul_nonneg (inv_pos.mpr (normalScale_pos B hx hρ.2.2.2.1)).le
      (hs.action_left hB h.close hρ)
  intro hw
  obtain ⟨ρ,hρ⟩ := boundary_at hB hy hw
  let u := unitOut B p ρ j.2.2
  refine ⟨ρ,hρ,?_⟩
  change 0 < fderiv ℝ (vary e _ _) j (0,(0,u))
  rw [hh,hm.df hx hy,together_df (h.close.reg hB) ht]
  change 0 < fderiv ℝ A.action _ (0,u) + fderiv ℝ τ _ 0 +
    e * (fderiv ℝ _ j.1.2 0 + fderiv ℝ _ j.2.2 u)
  rw [map_zero,map_zero,add_zero,zero_add]
  refine add_pos_of_nonneg_of_pos ?_ (mul_pos he (hm.at_chart hB hρ))
  have hu : ((0:Vec d),u) = (normalScale B p ρ j.2.2)⁻¹ •
      ((0:Vec d),chartGrad B p ρ j.2.2) := by simp [u,unitOut]
  rw [hu,map_smul,smul_eq_mul]
  exact mul_nonneg (inv_pos.mpr (normalScale_pos B hy hρ.2.2.2.1)).le
    (hs.action_right hB h.close hρ)

end Rays

end RobustWave
