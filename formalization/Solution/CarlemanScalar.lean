module

public import Solution.CarlemanWall

/-! The squared scalar Carleman estimate for all smooth Dirichlet tests carried by a coercive patch, including patches meeting the physical wall. -/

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

variable {O : Set (ℝ × X)} {c K R : ℝ}
theorem weighted_int (hB : Admissible B) (b s : ℝ) (hg : Reg d g) (hφ : Reg d φ) :
    Integrable (weighted B s φ g) (slab B.vol b) := by
  apply hB.slab_int
  have he := (e_reg s).continuous
  have hp := (power_reg hB hg).continuous
  have h := hφ.continuous
  have h' := hg.continuous
  unfold weighted
  fun_prop

theorem weighted_box_int (hB : Admissible B) (b s : ℝ) (hg : Reg d g) (hφ : Reg d φ) :
    Integrable (fun z ↦ e s (φ z)^2 * box B g z^2) (slab B.vol b) :=
  hB.slab_int b ((((e_reg s).continuous.comp hφ.continuous).pow 2).mul
    ((box_reg hB hg).continuous.pow 2))

theorem Positive.scalar (h : Positive B O φ β c K) (hB : Admissible B)
    (hb : -b ≤ b) (hg : Reg d g) (hz : ∀ t, ∀ x ∈ frontier B.D, g (t,x) = 0)
    (hsupp : tsupport g ⊆ O)
    (ht : ∀ z ∈ tsupport g, z.1 ∈ Ioo (-b) b)
    (hw : ∀ z ∈ tsupport g, z.2 ∈ frontier B.D → traceD B φ z ≤ R)
    (hs : 0 ≤ s) (hk : K ≤ c*s) :
    c/(1+K)*(∫ z, weighted B s φ g z ∂μ) ≤
      2*(∫ z, e s (φ z)^2 * box B g z^2 ∂μ) +
      2*s*R*(∫ z, e s (φ z)^2 * traceD B g z^2 ∂ν) := by
  have hi := (weighted_int hB b s hg h.reg).const_mul (c/(1+K))
  have hj := hB.slab_int b (current_reg hB (conj_reg h.reg hg s) h.reg s β).continuous
  have hq := (weighted_box_int hB b s hg h.reg).const_mul 2
  have hv := integral_mono (hi.add hj) hq (fun z ↦ by
    simp only [Pi.add_apply]
    rw [← mul_assoc]
    exact h.volume hB hg hsupp hs hk z)
  have hw' := current_bound hB hb hg h.reg hz ht hw hs β
  erw [integral_add hi hj,integral_const_mul,integral_const_mul] at hv
  linarith only [hv,hw']

end Lorentz

end RobustWave
