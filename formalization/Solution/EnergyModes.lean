module

public import Solution.Modes
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! A matching orthonormal basis on the energy side. Its coefficient map is the spectral square root of the shifted Dirichlet Laplacian. -/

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

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {hB : Admissible B} {u v w : X → Vec n}

namespace Modes
variable (D : Modes hB n)
local notation "L" => Lp (Vec n) 2 B.vol
local notation "H" => H₀ hB n
local notation "T" => H₀.value hB n

def normal (i : D.idx) : H := (D.freq i)⁻¹ • D.U i

theorem normal_pair (i : D.idx) (v : H) :
    ⟪D.normal i,v⟫ = D.freq i * ⟪D.b i,T v⟫ := by
  rw [normal,real_inner_smul_left,D.variational,← D.freq_sq]
  field_simp [(D.freq_pos i).ne']

theorem normal_val (i : D.idx) : T (D.normal i) = (D.freq i)⁻¹ • D.b i := by
  rw [normal,map_smul,D.val]

theorem orthonormal : Orthonormal ℝ D.normal := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [D.normal_pair,D.normal_val,real_inner_smul_right,orthonormal_iff_ite.mp D.b.orthonormal]
  split_ifs with h
  · subst j
    rw [mul_one,mul_inv_cancel₀ (D.freq_pos _).ne']
  · rw [mul_zero,mul_zero]

theorem total : (Submodule.span ℝ (range D.normal))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ H₀.value_injective hB n ?_
  apply hilbert_inner_ext D.b
  intro i
  have h := (Submodule.mem_orthogonal _ _).mp hv (D.normal i)
    (Submodule.subset_span (mem_range_self i))
  rw [D.normal_pair] at h
  rw [map_zero,inner_zero_right]
  exact (mul_eq_zero.mp h).resolve_left (D.freq_pos _).ne'

def a : HilbertBasis D.idx ℝ H := HilbertBasis.mkOfOrthogonalEqBot D.orthonormal D.total

theorem a_eq (i : D.idx) : D.a i = D.normal i := by
  rw [a,HilbertBasis.coe_mkOfOrthogonalEqBot]

theorem a_val (i : D.idx) : T (D.a i) = (D.freq i)⁻¹ • D.b i := by
  rw [D.a_eq,D.normal_val]

theorem a_pair (i : D.idx) (v : H) :
    ⟪D.a i,v⟫ = D.freq i * ⟪D.b i,T v⟫ := by
  rw [D.a_eq,D.normal_pair]

theorem b_pair (i : D.idx) (v : H) :
    ⟪D.b i,T v⟫ = (D.freq i)⁻¹ * ⟪D.a i,v⟫ := by
  rw [D.a_pair,inv_mul_cancel_left₀ (D.freq_pos _).ne']

def root : H ≃ₗᵢ[ℝ] L := D.a.repr.trans D.b.repr.symm

theorem root_coeff (i : D.idx) (v : H) : ⟪D.b i,D.root v⟫ = ⟪D.a i,v⟫ := by
  rw [← D.b.repr_apply_apply,root,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply,D.a.repr_apply_apply]

theorem root_inv_coeff (i : D.idx) (v : L) :
    ⟪D.a i,D.root.symm v⟫ = ⟪D.b i,v⟫ := by
  rw [← D.root_coeff,LinearIsometryEquiv.apply_symm_apply]

theorem adjoint_coeff (i : D.idx) (v : L) :
    ⟪D.a i,(T).adjoint v⟫ = (D.freq i)⁻¹ * ⟪D.b i,v⟫ := by
  rw [ContinuousLinearMap.adjoint_inner_right,D.a_val,real_inner_smul_left]

theorem test_coeff (i : D.idx) (u : Core hB n) :
    ⟪D.b i,u.shifted⟫ = D.freq i * ⟪D.a i,Core.embed hB n u⟫ := by
  rw [D.core_form,D.a_pair,H₀.value_embed,← mul_assoc,← sq,D.freq_sq]

end Modes

end RobustWave
