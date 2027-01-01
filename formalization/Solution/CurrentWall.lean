module

public import Solution.CarlemanIdentity

/-! The four divergences integrate to the signed physical wall term. Dirichlet values, unrestricted normal derivatives and time endpoints are handled separately. -/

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

structure Transfers (B : Body d X) (b : ℝ) (a g : ℝ × X → ℝ) : Prop where
  vol : Integrable a (slab B.vol b)
  area : Integrable g (slab B.area b)
  eq : (∫ z, a z ∂slab B.vol b) = ∫ z, g z ∂slab B.area b

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem Transfers.add (h : Transfers B b a g) (k : Transfers B b r q) :
    Transfers B b (fun z ↦ a z + r z) (fun z ↦ g z + q z) := by
  refine ⟨h.vol.add k.vol,h.area.add k.area,?_⟩
  rw [integral_add h.vol k.vol,integral_add h.area k.area,h.eq,k.eq]

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem Transfers.scale (h : Transfers B b a g) (s : ℝ) :
    Transfers B b (fun z ↦ s*a z) (fun z ↦ s*g z) := by
  refine ⟨h.vol.const_mul s,h.area.const_mul s,?_⟩
  rw [integral_const_mul,integral_const_mul,h.eq]

theorem transfers (hB : Admissible B) (hb : -b ≤ b) (ha : Reg d a) (hg : Reg d g)
    (hz : Ends b a) :
    Transfers B b (div B a g) (fun z ↦ a z * traceD B g z) :=
  ⟨hB.slab_int b (div_reg hB ha hg).continuous,wall_int hB b ha hg,green hB hb ha hg hz⟩

theorem current_wall (hB : Admissible B) (hb : -b ≤ b)
    (ha : Reg d a) (hp : Reg d φ)
    (hz : ∀ t, ∀ x ∈ frontier B.D, a (t,x) = 0)
    (he : Ends b a) (hd : ∀ g, Ends b (G B a g)) (s β : ℝ) :
    (∫ z, current B s β φ a z ∂μ) =
      ∫ z, -2*s * traceD B φ z * traceD B a z^2 ∂ν := by
  have : IsFiniteMeasure B.area := hB.2.2.2.2.2.2.2.1
  have h₁ := transfers hB hb (G_reg hB hp ha) ha (by
    intro t ht x
    rw [G_symm,hd _ t ht x])
  have h₂ := transfers hB hb (G_reg hB ha ha) hp (hd a)
  have h₃ := transfers hB hb (((G_reg hB hp hp).mul ha).mul ha) hp (by
    intro t ht x
    simp [he t ht x])
  have h₄ := transfers hB hb ha ha he
  have h := (((h₁.scale (-4*s)).add (h₂.scale (2*s))).add (h₃.scale (-2*s^3))).add
    (h₄.scale (-4*β*s))
  refine h.eq.trans (integral_congr_ae ?_)
  filter_upwards [slab_support b isClosed_frontier.measurableSet hB.area_ae] with z hmem
  have h0 : a z = 0 := hz _ _ hmem.2
  simp only [Pi.mul_apply,h0,G_symm B φ a,wall_dot hB ha hz hmem.2]
  ring

end Lorentz

end RobustWave
