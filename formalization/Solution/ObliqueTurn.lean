module

public import Solution.TwoSeeds

/-! The unit sphere in the affine tangent hyperplane admits arbitrarily small transverse turns. -/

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


def reflectUnit (B : Body d X) (p : X) (x w u : Vec d) :=
  w - (2*gForm B p x w u / gForm B p x u u) • u

variable [IsManifold (Iₑ d) ∞ X]

theorem Light.reflect (hw : Light B p x l w) (hx : x ∈ (chartAt (Vec d) p).target)
    (hu : l (0,u)=0) (hn : u ≠ 0) : Light B p x l (reflectUnit B p x w u) := by
  have hp := (gForm_pos B hx hn).ne'
  constructor
  · simp only [reflectUnit,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,
      gForm_symm B p x u w,hw.1]
    field_simp
    ring
  unfold reflectUnit
  rw [show ∀ t : ℝ, ((1:ℝ),w-t • u) = (1,w) - t • ((0:ℝ),u) by intros; simp]
  rw [map_sub,map_smul,hw.2,hu,smul_zero,sub_zero]

theorem Light.turn (hw : Light B p x l w) (hx : x ∈ (chartAt (Vec d) p).target)
    (hg : k w = 0) (hu : l (0,u) = 0) (hv : l (0,v)=0)
    (hn : u ≠ 0) (ho : gForm B p x w u = 0) (hd : gForm B p x w v ≠ 0)
    (hk : k v ≠ 0) {Q : Vec d → Prop} (hq : ∀ᶠ y in 𝓝 w, Light B p x l y → Q y) :
    ∃ y, Q y ∧ k y ≠ 0 := by
  let Y := fun t : ℝ ↦ u + t • v
  have hy : Continuous Y := continuous_const.add (continuous_id.smul continuous_const)
  have he : Y 0 = u := by simp [Y]
  have hp : gForm B p x (Y 0) (Y 0) ≠ 0 := by rw [he]; exact (gForm_pos B hx hn).ne'
  have hc : ContinuousAt (fun t ↦ reflectUnit B p x w (Y t)) 0 := by
    unfold reflectUnit
    fun_prop
  have ht : Tendsto (fun t ↦ reflectUnit B p x w (Y t)) (𝓝 0) (𝓝 w) := by
    simpa only [reflectUnit,he,ho,mul_zero,zero_div,zero_smul,sub_zero] using hc.tendsto
  have hne : ∀ᶠ t in 𝓝[>] (0:ℝ), k (Y t) ≠ 0 := by
    by_cases h' : k u = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      unfold Y
      rw [map_add,map_smul,smul_eq_mul,h',zero_add]
      exact mul_ne_zero (ne_of_gt ht) hk
    exact mem_nhdsWithin_of_mem_nhds ((k.continuous.comp hy).continuousAt.eventually
      (isOpen_ne.mem_nhds (show k (Y 0) ≠ 0 by rwa [he])))
  obtain ⟨t,⟨ht',ht''⟩,ht₀⟩ := ((hne.and ((ht.mono_left nhdsWithin_le_nhds).eventually hq)).and
    self_mem_nhdsWithin).exists
  have hn' : Y t ≠ 0 := by intro h; exact ht' (by rw [h,map_zero])
  have hm : l (0,Y t) = 0 := by
    rw [show ((0:ℝ),Y t) = (0,u) + t • ((0:ℝ),v) by simp [Y],map_add,map_smul,hu,hv]
    simp
  refine ⟨_,ht'' (hw.reflect hx hm hn'),?_⟩
  rw [reflectUnit,map_sub,map_smul,smul_eq_mul,hg,zero_sub,neg_ne_zero]
  have ha : gForm B p x w (Y t) ≠ 0 := by
    simp only [Y,map_add,map_smul,smul_eq_mul,ho,zero_add]
    exact mul_ne_zero (ne_of_gt ht₀) hd
  exact mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero ha) (gForm_pos B hx hn').ne') ht'

end Rays

end RobustWave
