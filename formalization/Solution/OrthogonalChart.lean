module

public import Solution.OrthogonalFamily

/-! The coframe and frame convert Euclidean directions and covectors to the actual chart metric. -/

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

namespace Ortho
variable {n : ℕ} {ρ : Vec d → ℝ} {G : Vec d →L[ℝ] Vec d →L[ℝ] ℝ}
  {U : Fin n → Vec d} {V : Fin n → Vec d → Vec d}


def basis (U : Fin n → Vec d) : Vec n →L[ℝ] Vec d :=
  ∑ i, (EuclideanSpace.proj i).smulRight (U i)

theorem basis_eval (U : Fin n → Vec d) (a : Vec n) : basis U a = ∑ i, a i • U i := by
  simp [basis]

theorem basis_axis (U : Fin n → Vec d) (i : Fin n) : basis U (axis i) = U i := by
  simp [basis_eval,axis,PiLp.single_apply,ite_smul]

theorem basis_reg (h : ∀ i, Sm (V i)) :
    Sm (fun x ↦ basis (eval V x)) :=
  ContDiff.sum fun i _ ↦ ((ContinuousLinearMap.smulRightL ℝ (Vec n) (Vec d))
    (EuclideanSpace.proj i)).contDiff.comp (h i)

theorem pair (h : Unit G U) (a b : Vec n) :
    G (basis U a) (basis U b) = ⟪a,b⟫ := by
  rw [basis_eval,basis_eval]
  simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,h _ _]
  simp [PiLp.inner_apply,mul_comm]

def Iso (B : Body d X) (p : X) (x : Vec d) (F : Vec d →L[ℝ] Vec d) :=
  ∀ a b, gForm B p x (F a) (F b) = ⟪a,b⟫

variable {F : Vec d →L[ℝ] Vec d} (h : Iso B p x F)
include h

theorem Iso.inj : Function.Injective F := by
  intro a b ha
  have he := h (a-b) (a-b)
  rw [map_sub,ha,sub_self,map_zero,real_inner_self_eq_norm_sq] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he.symm))

theorem Iso.surj : Function.Surjective F :=
  (LinearMap.injective_iff_surjective (f:=F.toLinearMap)).mp h.inj

omit h in
def read (F : Vec d →L[ℝ] Vec d) (l : Vec d →L[ℝ] ℝ) : Vec d :=
  WithLp.toLp 2 fun i ↦ l (F (axis i))

omit h in
theorem read_apply (F : Vec d →L[ℝ] Vec d) (l : Vec d →L[ℝ] ℝ) (i : Fin d) :
    read F l i = l (F (axis i)) := rfl

omit h in
theorem dual (F : Vec d →L[ℝ] Vec d) (l : Vec d →L[ℝ] ℝ) (a : Vec d) :
    ⟪read F l,a⟫ = l (F a) := by
  conv_rhs => rw [←sum_axis a]
  simp [PiLp.inner_apply,read_apply,map_sum]

theorem Iso.read_metric (u : Vec d) : F (read F (gForm B p x u)) = u := by
  obtain ⟨a,rfl⟩ := h.surj u
  congr 1
  ext i
  rw [read_apply,h]
  simp [axis,EuclideanSpace.inner_single_right]

theorem Iso.norm (u : Vec d) : ‖read F (gForm B p x u)‖^2 = gForm B p x u u := by
  rw [←real_inner_self_eq_norm_sq,dual,h.read_metric]

end Ortho

end Rays

end RobustWave
