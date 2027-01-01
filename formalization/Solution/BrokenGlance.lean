module

public import Solution.ObliqueTurn

/-! A nonzero derivative along a nearby unit wall tangent rules out exclusively glancing good directions. -/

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


def clear (l : Cov d) (n u : Vec d) := u - (l (0,u) / l (0,n)) • n

theorem clear_zero (hn : l (0,n) ≠ 0) (u : Vec d) : l (0,clear l n u) = 0 := by
  rw [show ((0:ℝ),clear l n u) = (0,u) - (l (0,u)/l (0,n)) • ((0:ℝ),n) by simp [clear],
    map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]

theorem clear_keeps (hn : l (0,n) ≠ 0) (hk : k n ≠ 0) (hu : k u = 0) (h : u ≠ 0) :
    clear l n u ≠ 0 := by
  intro he
  have hh := congr_arg k he
  simp only [clear,map_sub,map_smul,smul_eq_mul,hu,map_zero,zero_sub,neg_eq_zero,
    mul_eq_zero,div_eq_zero_iff,hk,hn,or_false] at hh
  exact h (by simpa [clear,hh] using he)

variable [IsManifold (Iₑ d) ∞ X]

theorem Light.oblique (hw : Light B p x l w) (hx : x ∈ (chartAt (Vec d) p).target)
    (hg : k w = 0) (hn : l (0,sharp B p x k) ≠ 0)
    (hu : gForm B p x v v = 1) (hp : 0 < gForm B p x w v)
    (hv : k v = 0) (hl : l (1,v) ≠ 0)
    {Q : Vec d → Prop} (hq : ∀ᶠ y in 𝓝 w, Light B p x l y → Q y) :
    ∃ y, Q y ∧ k y ≠ 0 := by
  let n := sharp B p x k
  have hk : k ≠ 0 := by
    intro hzero
    have hh : n = 0 := by simp [n,sharp,hzero]
    apply hn
    rw [show sharp B p x k = 0 from hh]
    exact map_zero l
  have hk' := (sharp_pos B hx hk).ne'
  have hw' : gForm B p x w n = 0 := (gForm_symm _ _ _ _ _).trans ((sharp_apply B hx k w).trans hg)
  have hv' : v-w ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact hl hw.2)
  let a := gForm B p x w v
  have h₁ : a < 1 := by
    have h' := gForm_pos B hx hv'
    simp only [map_sub,sub_apply,gForm_symm B p x v w,hu,hw.1] at h'
    unfold a
    linarith
  have h₂ : v - a • w ≠ 0 := by
    have hh : 0 < 1-a^2 := by nlinarith [show 0<a from hp]
    intro he
    have h' := sub_eq_zero.mp he
    simp only [h',map_smul,smul_apply,smul_eq_mul,hw.1] at hu
    nlinarith
  have ht : l (0,v-w) ≠ 0 := by
    rw [show ((0:ℝ),v-w) = (1,v) - ((1:ℝ),w) by simp,map_sub,hw.2,sub_zero]
    exact hl
  refine hw.turn (u:=clear l n (v - a • w)) (v:=clear l n (v-w)) hx hg
    (clear_zero hn _) (clear_zero hn _) (clear_keeps hn hk' (by simp [hv,hg]) h₂) ?_ ?_ ?_ hq
  · simp [clear,hw',hw.1,a]
  · simp only [clear,map_sub,map_smul,smul_eq_mul,hw',mul_zero,sub_zero,hw.1]
    exact sub_ne_zero.mpr h₁.ne
  simp only [clear,map_sub,map_smul,smul_eq_mul,hv,hg,sub_zero,zero_sub,neg_ne_zero]
  exact mul_ne_zero (div_ne_zero ht hn) hk'

end Rays

end RobustWave
