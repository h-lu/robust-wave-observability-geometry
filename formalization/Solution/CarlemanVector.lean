module

public import Solution.CarlemanScalar
public import Solution.MultiplierTime

/-! The same local estimate in every finite Euclidean target with identical constants. The gradient length and normal readout are exactly the ones in the original problem. -/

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

def density (B : Body d X) (s : ℝ) (w : ℝ × X → Vec n) (z : ℝ × X) :=
  s*(gradLength B w z ^ 2 + ‖dt w z‖^2) + s^3*‖w z‖^2

theorem density_sum (B : Body d X) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (s : ℝ) (φ : ℝ × X → ℝ) (z : ℝ × X) :
    e s (φ z)^2 * density B s w z = ∑ i, weighted B s φ (compReal i w) z := by
  simp only [density,gradLength,gradSize_sq,gradPair_components B
    (space_reg hw z.1 z.2) (space_reg hw z.1 z.2),EuclideanSpace.real_norm_sq_eq,
    Finset.mul_sum,← Finset.sum_add_distrib,weighted,power,dot,compReal,dt_map _ hw]
  rfl

theorem box_component (B : Body d X) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (z : ℝ × X) (i : Fin n) :
    box B (compReal i w) z = -(waveOp B w z i) := by
  let L := (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ)
  have hh : spaceLap B (compReal i w) z = L (spaceLap B w z) :=
    lap_map B L (space_reg hw z.1 z.2)
  rw [box,hh,compReal,dt_map _ hw,dt_map _ (dt_reg hw),waveOp,PiLp.sub_apply,neg_sub]
  rfl

theorem box_sum (B : Body d X) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (s : ℝ) (φ : ℝ × X → ℝ) (z : ℝ × X) :
    e s (φ z)^2 * ‖waveOp B w z‖^2 =
      ∑ i, e s (φ z)^2 * box B (compReal i w) z ^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,Finset.mul_sum,box_component B hw,neg_sq]

theorem wall_sum (B : Body d X) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (s : ℝ) (φ : ℝ × X → ℝ) (z : ℝ × X) :
    e s (φ z)^2 * ‖traceD B w z‖^2 =
      ∑ i, e s (φ z)^2 * traceD B (compReal i w) z ^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hh : traceD B (compReal i w) z = traceD B w z i :=
    normalD_map B (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ) (space_reg hw z.1 z.2)
  rw [hh]

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] in
theorem comp_supported (i : Fin n) (w : ℝ × X → Vec n) :
    tsupport (compReal i w) ⊆ tsupport w := by
  apply closure_mono
  intro z hz hw
  exact hz (by rw [compReal,Function.comp_apply,hw,map_zero])

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {O : Set (ℝ × X)} {c K R : ℝ}

theorem Positive.vector (h : Positive B O φ β c K) (hB : Admissible B)
    (hb : -b ≤ b) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (hz : ∀ t, ∀ x ∈ frontier B.D, w (t,x) = 0) (hsupp : tsupport w ⊆ O)
    (ht : ∀ z ∈ tsupport w, z.1 ∈ Ioo (-b) b)
    (hwall : ∀ z ∈ tsupport w, z.2 ∈ frontier B.D → traceD B φ z ≤ R)
    (hs : 0 ≤ s) (hk : K ≤ c*s) :
    c/(1+K)*(∫ z, e s (φ z)^2 * density B s w z ∂slab B.vol b) ≤
      2*(∫ z, e s (φ z)^2 * ‖waveOp B w z‖^2 ∂slab B.vol b) +
      2*s*R*(∫ z, e s (φ z)^2 * ‖traceD B w z‖^2 ∂slab B.area b) := by
  have hc := RellichField.component hw
  simp_rw [density_sum B hw,box_sum B hw,wall_sum B hw]
  rw [integral_finsetSum _ (fun i _ ↦ weighted_int hB b s (hc i) h.reg),
    integral_finsetSum _ (fun i _ ↦ weighted_box_int hB b s (hc i) h.reg),
    integral_finsetSum _ (fun i _ ↦ weighted_trace_int hB b s (hc i) h.reg),
    Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ h.scalar hB hb (hc i)
    (fun t x hx ↦ by simp [compReal,hz t x hx]) ((comp_supported i w).trans hsupp)
    (fun z h ↦ ht z (comp_supported i w h)) (fun z h ↦ hwall z (comp_supported i w h)) hs hk

end Lorentz

end RobustWave
