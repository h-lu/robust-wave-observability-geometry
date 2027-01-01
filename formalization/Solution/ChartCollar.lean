module

public import Solution.LocalRegularity
public import Solution.HalfBootstrap

/-! Nested cutoffs in a fixed patch. The larger localization is uncut wherever the smaller tests are nonzero. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

open Metric Real TopologicalSpace TauCeti TauCeti.PDE
open scoped NNReal Distributions Gradient
variable {m : ℕ}
local notation "V" => Vec (m+1)
local notation "I" => Fin (m+1)
local notation "e" => EuclideanSpace.basisFun I ℝ
local notation "H" => upper m
local notation "μ₊" => Measure.restrict (volume : Measure V) H
local notation "H1" => W1p volume H 2
local notation "H₀₁" => W1p0 volume H 2
local notation "Hs" k:max => Wkp volume H 2 k
local notation "value₁" => W1p.value
local notation "reg" => ContDiff ℝ ∞
local notation "Weak" => HasWeakLineDerivOn volume H
variable {k l : ℕ} {K : Set (Vec (m+1))} {f g h : Vec (m+1) → ℝ} {w u : W1p volume (upper m) 2}
  {a : Vec (m+1) → Matrix (Fin (m+1)) (Fin (m+1)) ℝ} {i j : (Fin (m+1))} {v : Vec (m+1)}
variable {D : Fin (m+1) → W1p volume (upper m) 2}

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (m+1)) X] [MeasurableSpace X]
    {B : Body (m+1) X} [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X] [T2Space X] [BorelSpace X]
    [SecondCountableTopology X] {n : ℕ} {C : Piece B} {hB : Admissible B}
    {x : X} {y : Vec (m+1)}
open WallSobolev


namespace Plateau
variable (R : Plateau C)

omit [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem θ_compact : HasCompactSupport R.θ :=
  C.compact.of_isClosed_subset (isClosed_tsupport _) (R.supp.trans interior_subset)

omit [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X] [BorelSpace X] [SecondCountableTopology X] in
theorem push_supp (f : V → ℝ) : tsupport (R.push f) ⊆ C.P.ψ '' tsupport R.θ := by
  refine closure_minimal ?_ (R.θ_compact.image_of_continuousOn
    (C.P.ψ.continuousOn.mono (C.P.src.symm ▸
      R.supp.trans (interior_subset.trans C.loc)))).isClosed
  intro z hz
  have ht : z ∈ C.P.ψ.target := by_contra fun hn ↦ hz (R.zero_out hn f)
  refine ⟨C.P.ψ.symm z,subset_tsupport _ ?_,C.P.ψ.right_inv ht⟩
  intro he
  apply hz
  rw [(R.inside ht _).eq_of_nhds,Function.comp_apply,Pi.mul_apply,he,zero_mul]

def wide : Piece B where
  P := C.P
  χ := R.push 1
  «reg» := R.smooth contDiff_const
  supp := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := R.push_supp 1 hz
    exact C.P.to_patch (C.loc (interior_subset (R.supp hy)))
  K := C.K
  compact := C.compact
  loc := C.loc
  small := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨y,hy,rfl⟩ := R.push_supp 1 hz
    rw [C.P.ψ.left_inv (C.P.src.symm ▸ C.loc (interior_subset (R.supp hy)))]
    exact R.supp hy

omit [BorelSpace X] [SecondCountableTopology X] in
theorem wide_eq (i : Fin n) (U : X → Vec n) (hy : y ∈ C.P.e.source)
    (hr : ∀ᶠ z in 𝓝 y, R.θ z = 1) :
    R.wide.localize i U =ᶠ[𝓝 y] compReal i U ∘ C.P.ψ := by
  filter_upwards [R.on_patch_near hy 1,hr] with z hz hz'
  change R.push 1 (C.P.ψ z) * _ = U (C.P.ψ z) i
  rw [Function.comp_apply] at hz
  rw [hz,Pi.mul_apply,hz',Pi.one_apply,one_mul,one_mul]
  rfl

omit [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X] [BorelSpace X] [SecondCountableTopology X] in
theorem thin : ∃ Q : Plateau C, ∀ y, Q.θ y ≠ 0 → ∀ᶠ z in 𝓝 y, R.θ z = 1 := by
  have hc := C.χ_compact.image_of_continuousOn (C.P.ψ.continuousOn_symm.mono C.supp)
  have h : C.P.ψ.symm '' tsupport C.χ ⊆
      interior C.K ∩ interior (R.θ ⁻¹' {1}) := by
    rintro z ⟨x,hx,rfl⟩
    exact ⟨C.small (mem_image_of_mem _ hx),mem_interior_iff_mem_nhds.mpr (R.one x hx)⟩
  obtain ⟨θ,hr,hb,h1,_,hs⟩ := hc.exists_contDiff_cutoff_eventuallyEq_one
    (isOpen_interior.inter isOpen_interior) h
  exact ⟨⟨θ,hr,fun y ↦ hb (mem_range_self y),hs.trans inter_subset_left,
    fun _ hx ↦ h1 _ (mem_image_of_mem _ hx)⟩,
    fun y hy ↦ mem_interior_iff_mem_nhds.mp (hs (subset_tsupport θ hy)).2⟩

end Plateau

end RobustWave
