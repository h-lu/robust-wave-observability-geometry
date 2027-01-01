module

public import Solution.StrictTouch

/-! Project an affine vector field to the tangent of the parallel walls, controlling its first jet. -/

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


variable [IsManifold (Iₑ d) ∞ X]

theorem Boundary.tangent_jet (hb : Boundary B p ρ x)
    (hu : gForm B p x v v = 1) (hv : fderiv ℝ ρ x v = 0) :
    ∃ U : Vec d → Vec d, U x = v ∧
      (∀ᶠ y in 𝓝 x, SmAt U y ∧ fderiv ℝ ρ y (U y) = 0) ∧
      fderiv ℝ U x v = -gamma B p x v v -
        (spaceHess B p x ρ v v / fderiv ℝ ρ x (unitOut B p ρ x)) • unitOut B p ρ x := by
  let n := unitOut B p ρ x
  let G := gamma B p x v v
  let W := fun y ↦ v - gForm B p x v (y-x) • G
  let Q := fun y ↦ fderiv ℝ ρ y
  let a := fun y ↦ Q y (W y) / Q y n
  let U := fun y ↦ W y - a y • n
  have hn : 0 < Q x n := Flight.unit_positive hb
  have hw : Sm W := by unfold W; fun_prop
  have hq : Sm Q := hb.2.1.fderiv_right (by simp)
  have he : W x=v := by simp [W]
  have hx : a x = 0 := by simp [a,Q,he,hv]
  have hs : ∀ᶠ y in 𝓝 x, SmAt U y ∧ fderiv ℝ ρ y (U y) = 0 := by
    filter_upwards [(hq.continuous.continuousAt.clm_apply continuousAt_const).eventually
      (lt_mem_nhds hn)] with y hy
    have hy' : Q y n ≠ 0 := ne_of_gt hy
    have ha : SmAt a y := (hq.contDiffAt.clm_apply hw.contDiffAt).div
      (hq.contDiffAt.clm_apply contDiffAt_const) hy'
    refine ⟨hw.contDiffAt.sub (ha.smul contDiffAt_const),?_⟩
    change Q y (W y - a y • n)=0
    rw [map_sub,map_smul,smul_eq_mul,show a y=Q y (W y) / Q y n from rfl,div_mul_cancel₀ _ hy',sub_self]
  refine ⟨U,by simp [U,he,hx],hs,?_⟩
  have hw' : HasDerivAt (fun t : ℝ ↦ W (x+t • v)) (-G) 0 := by
    have ht := (hasDerivAt_const (0:ℝ) v).fun_sub ((hasDerivAt_id' (0:ℝ)).smul_const G)
    simpa [W,hu] using ht
  have h₁ := (along hq.contDiffAt (x:=x) v).clm_apply hw'
  have h₂ := (along hq.contDiffAt (x:=x) v).clm_apply (hasDerivAt_const (0:ℝ) n)
  have h₃ : HasDerivAt (fun t : ℝ ↦ a (x+t • v)) (spaceHess B p x ρ v v / Q x n) 0 := by
    have ht := h₁.div h₂ (by simpa using hn.ne')
    simp only [zero_smul,add_zero,he,show Q x v = 0 from hv,zero_mul,sub_zero,map_neg,
      ←sub_eq_add_neg] at ht
    rw [show ∀ z : ℝ, z * Q x n / (Q x n)^2 = z / Q x n by intro z; have := hn.ne'; field_simp] at ht
    exact ht
  exact (along hs.self_of_nhds.1 v).unique (hw'.fun_sub (h₃.smul_const n))

end Rays

end RobustWave
