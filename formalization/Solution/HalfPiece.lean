module

public import Solution.HalfForm

/-! Zero extensions from bounded coordinate pieces to the fixed Euclidean half-space. In particular, approximating any H¹₀ state in the audited norm yields convergent half-space Sobolev states. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (m+1)) X]
    [MeasurableSpace X] {B : Body (m+1) X}
local notation "V" => Vec (m+1)
local notation "Iₘ" => 𝓘(ℝ, Vec (m+1))


variable {n : ℕ} {u : X → Vec n} {x : X} {y : Vec (m+1)}

variable [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X]

namespace Piece
variable (C : Piece B)

open TauCeti TauCeti.PDE TopologicalSpace
open scoped Matrix NNReal Distributions
variable {hB : Admissible B}

omit [IsManifold Iₘ ∞ X] in
theorem le_upper : C.Ω ≤ upper m := fun _ hx ↦ hx.2

def full (i : Fin n) (u : Core hB n) : W1p0 volume (upper m) 2 :=
  W1p0.extendByZeroL C.le_upper (C.sob i u)

theorem full_energy (i : Fin n) (u : Core hB n)
    (a : V → Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (φ : 𝓓(upper m, ℝ)) :
    energyFormH1 a 0 0 (C.full i u).val (W1p.ofTestFunctionₗ volume (upper m) 2 φ) =
      ∫ y in (C.Ω : Set V), matrixBilinearForm (a y) (gradient (⇑φ) y)
        (gradient (C.localize i u.rep) y) := by
  rw [full,form_zero_extension]
  apply integral_congr_ae
  filter_upwards [C.sob_grad i u] with y hy
  rw [hy]

theorem full_value (i : Fin n) (u : Core hB n) :
    W1p.value (C.full i u).val =ᵐ[volume.restrict C.Ω] C.localize i u.rep := by
  rw [full,W1p0.value_extendByZeroL]
  refine (coeFn_extendByZeroLpₗᵢ_restrict ℝ C.Ω.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr C.le_upper) _).trans ?_
  have h := C.sob_val i u
  rw [W1p0.valueL_apply] at h
  exact h

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

theorem full_limit (i : Fin n) {u : ℕ → Core hB n} {U : H₀ hB n}
    (h : Tendsto (fun j ↦ Core.embed hB n (u j)) atTop (𝓝 U)) :
    ∃ w : W1p0 volume (upper m) 2, Tendsto (fun j ↦ C.full i (u j)) atTop (𝓝 w) := by
  have hc : CauchySeq u := by
    unfold CauchySeq
    rw [← (Core.embed hB n).isometry.isUniformInducing.cauchy_map_iff,Filter.map_map]
    exact h.cauchySeq
  have hs : CauchySeq (fun j ↦ C.sob i (u j)) :=
    hc.map (C.sobCLM hB i).uniformContinuous
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hs
  exact ⟨W1p0.extendByZeroL C.le_upper w,
    ((W1p0.extendByZeroL C.le_upper).continuous.tendsto w).comp hw⟩

end Piece

end RobustWave
