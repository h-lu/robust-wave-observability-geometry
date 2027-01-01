module

public import Solution.Lorentz

/-! Spacetime Green identities for fields supported away from the time faces. No sign is lost at the physical boundary. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w v : ℝ × X → Vec n} {A : Potential X n}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
namespace Lorentz
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

local notation "μ" => slab B.vol b
local notation "ν" => slab B.area b

def Ends (b : ℝ) (a : ℝ × X → ℝ) :=
  ∀ t, t = -b ∨ t = b → ∀ x : X, a (t,x) = 0

theorem time_integral (hB : Admissible B) (hb : -b ≤ b) (ha : Reg d a) (hz : Ends b a) :
    ∫ z, dt a z ∂μ = 0 := by
  have := hB.volumeFacts.finite
  have ht : b ∈ J b := ⟨hb,le_rfl⟩
  have hd := (dt_reg ha).continuous
  have hg := hB.slab_int b hd
  have hh := integrated_FTC ht hg
    (.of_forall fun x ↦ (hd.comp (continuous_id.prodMk (continuous_const (y := x)))).continuousOn)
    (hB.vol_int (space_reg ha b).continuous.continuousOn)
    (hB.vol_int (space_reg ha (-b)).continuous.continuousOn)
    (.of_forall fun x t _ ↦ time_hasDeriv ha t x)
  rw [slab,integral_prod _ hg]
  simpa only [J,hz b (.inr rfl),hz (-b) (.inl rfl),integral_zero,zero_add] using hh.symm

theorem wall_int (hB : Admissible B) (b : ℝ) (ha : Reg d a) (hg : Reg d g) :
    Integrable (fun z ↦ a z * traceD B g z) (slab B.area b) := by
  have : IsFiniteMeasure B.area := hB.2.2.2.2.2.2.2.1
  exact slab_integrable hB.wall_compact hB.area_ae (ha.continuous.continuousOn.mul
    (hB.traceD_continuous hg b))

set_option maxHeartbeats 450000 in
theorem space_green (hB : Admissible B) (b : ℝ) (ha : Reg d a) (hg : Reg d g) :
    (∫ z, a z * spaceLap B g z + dot B a g z ∂slab B.vol b) =
      ∫ z, a z * traceD B g z ∂slab B.area b := by
  have := hB.volumeFacts.finite
  have : IsFiniteMeasure B.area := hB.2.2.2.2.2.2.2.1
  have hw := hB.slab_int b (f := fun z ↦ a z * spaceLap B g z + dot B a g z)
    ((ha.continuous.mul (hB.spaceLap_reg hg).continuous).add (dot_reg hB ha hg).continuous)
  rw [slab,slab,integral_prod _ hw,integral_prod _ (wall_int hB b ha hg)]
  apply integral_congr_ae
  filter_upwards with t
  let f := fun x ↦ a (t,x)
  let k := fun x ↦ g (t,x)
  have hh : (fun x ↦ a (t,x) * spaceLap B g (t,x) + dot B a g (t,x)) = greenTerm B f k := rfl
  have ht : (fun x ↦ a (t,x) * traceD B g (t,x)) = fun x ↦ f x * normalD B k x := rfl
  rw [hh,ht]
  exact hB.green (space_reg ha t) (space_reg hg t)

theorem green (hB : Admissible B) (hb : -b ≤ b) (ha : Reg d a) (hg : Reg d g)
    (hz : Ends b a) :
    (∫ z, div B a g z ∂μ) = ∫ z, a z * traceD B g z ∂ν := by
  have := hB.volumeFacts.finite
  have : IsFiniteMeasure B.area := hB.2.2.2.2.2.2.2.1
  let w := fun z ↦ a z * spaceLap B g z + dot B a g z
  have hw := hB.slab_int b (show Continuous w from
    (ha.continuous.mul (hB.spaceLap_reg hg).continuous).add (dot_reg hB ha hg).continuous)
  have hq : Reg d (a * dt g) := ha.mul (dt_reg hg)
  have hdt := time_integral hB hb hq (by
    intro t ht x
    rw [Pi.mul_apply,hz t ht x,zero_mul])
  have he : div B a g = fun z ↦ w z - dt (a * dt g) z := by
    funext z
    rw [div,G,box,dt_mul ha (dt_reg hg)]
    unfold w
    ring
  rw [he,integral_sub hw (hB.slab_int b (dt_reg hq).continuous),hdt,sub_zero]
  exact space_green hB b ha hg

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem wall_dot (hB : Admissible B) (hg : Reg d g)
    (hz : ∀ t, ∀ x ∈ frontier B.D, g (t,x) = 0) (hx : z.2 ∈ frontier B.D)
    (a : ℝ × X → ℝ) :
    G B g a z = traceD B g z * traceD B a z := by
  have hd : dt g z = 0 := by
    unfold dt
    simp [fun t ↦ hz t z.2 hx]
  rw [G,hd,zero_mul,sub_zero]
  exact wall_gradient hB (space_reg hg z.1) (hz z.1) hx _

end Lorentz

end RobustWave
