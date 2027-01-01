module

public import Solution.PieceIntegral
public import Solution.EnergySpace
public import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-! Factor the localized maps into Tau Ceti's actual W¹,²₀ using a zero trace on the entire auxiliary boundary. Identify the ordinary value, derivative and norm before extending from the core. -/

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

open TauCeti

abbrev Space := W1p0 volume C.Ω 2
abbrev L := Lp ℝ 2 (volume.restrict (C.Ω : Set V))

set_option maxHeartbeats 800000 in
theorem exists_w (hB : Admissible B) (i : Fin n) (hu : Test B u) :
    ∃ v : C.Space, W1p0.valueL v =ᵐ[volume.restrict C.Ω] C.localize i u ∧
      W1p.gradient v.val =ᵐ[volume.restrict C.Ω] gradient (C.localize i u) := by
  have h : ContDiffOn ℝ 1 (C.localize i u) C.P.e.source :=
    fun _ hy ↦ ((C.localize_reg i hu hy).of_le (by simp)).contDiffWithinAt
  obtain ⟨v,hv,hg⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (p := 2) (Omega := C.Ω) C.P.e.open_source h C.compact C.sub C.loc
  have h0 := W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num : (2:ℝ≥0∞) ≠ ⊤)
    C.bounded (h.continuousOn.mono (C.cl_sub.trans C.loc)) (fun _ ↦ C.on_frontier hB i hu) hv
  refine ⟨⟨v,h0⟩,?_,hg⟩
  rw [W1p0.valueL_apply]
  exact hv

variable {hB : Admissible B}
def sob (i : Fin n) (u : Core hB n) : C.Space := (C.exists_w hB i u.test).choose

theorem sob_val (i : Fin n) (u : Core hB n) :
    W1p0.valueL (C.sob i u) =ᵐ[volume.restrict C.Ω] C.localize i u.rep :=
  (C.exists_w hB i u.test).choose_spec.1

theorem sob_grad (i : Fin n) (u : Core hB n) :
    W1p.gradient (C.sob i u).val =ᵐ[volume.restrict C.Ω] gradient (C.localize i u.rep) :=
  (C.exists_w hB i u.test).choose_spec.2

theorem sob_norm (i : Fin n) (u : Core hB n) :
    ‖C.sob i u‖ ^ 2 = ∫ y in (C.Ω : Set V), C.coordSq i u.rep y := by
  let v := (C.sob i u).val
  have h₁ := Lp.memLp (W1p.value v)
  have h₂ := Lp.memLp (W1p.gradient v)
  change ‖v‖ ^ 2 = _
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    ← l2_norm_of_rep (EventuallyEq.rfl (f := ⇑(W1p.value v))),
    ← l2_norm_of_rep (EventuallyEq.rfl (f := ⇑(W1p.gradient v))),
    l2_sq h₁,l2_sq h₂,← integral_add h₁.norm.integrable_sq h₂.norm.integrable_sq]
  apply integral_congr_ae
  filter_upwards [C.sob_val i u,C.sob_grad i u] with y hyv hyg
  rw [W1p0.valueL_apply] at hyv
  change W1p.value v y = _ at hyv
  change W1p.gradient v y = _ at hyg
  rw [hyv,hyg,coordSq,gradient,LinearIsometryEquiv.norm_map]

omit [IsManifold Iₘ ∞ X] in
theorem ext_space {v w : C.Space} (h : W1p0.valueL v = W1p0.valueL w) : v = w :=
  by
    rw [W1p0.valueL_apply,W1p0.valueL_apply] at h
    exact Subtype.ext (W1p.ext_value h)

set_option maxHeartbeats 600000 in
def sobLin (hB : Admissible B) (i : Fin n) : Core hB n →ₗ[ℝ] C.Space where
  toFun := C.sob i
  map_add' v w := by
    apply C.ext_space
    rw [map_add]
    apply Lp.ext
    filter_upwards [C.sob_val i (v+w),C.sob_val i v,C.sob_val i w,
      Lp.coeFn_add (W1p0.valueL (C.sob i v)) (W1p0.valueL (C.sob i w))] with y ha hv hw he
    simp only [he,Pi.add_apply,ha,hv,hw,localize,Core.rep_add,PiLp.add_apply,mul_add]
  map_smul' r v := by
    apply C.ext_space
    simp only [RingHom.id_apply,map_smul]
    apply Lp.ext
    filter_upwards [C.sob_val i (r • v),C.sob_val i v,
      Lp.coeFn_smul r (W1p0.valueL (C.sob i v))] with y ha hv he
    simp only [he,Pi.smul_apply,ha,hv,localize,Core.rep_smul,PiLp.smul_apply,smul_eq_mul]
    ring

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

theorem sob_bound (hB : Admissible B) (i : Fin n) :
    ∃ A : ℝ, ∀ u : Core hB n, ‖C.sob i u‖ ≤ A * ‖u‖ := by
  obtain ⟨M,hM,h⟩ := C.bound_integral hB
  refine ⟨Real.sqrt M,fun u ↦ le_of_sq_le_sq ?_ (by positivity)⟩
  rw [C.sob_norm,mul_pow,Real.sq_sqrt hM.le,u.norm_eq]
  exact h i u.test

def sobCLM (hB : Admissible B) (i : Fin n) : Core hB n →L[ℝ] C.Space :=
  (C.sobLin hB i).mkContinuous _ (C.sob_bound hB i).choose_spec

@[simp] theorem sobCLM_apply (i : Fin n) (u : Core hB n) :
    C.sobCLM hB i u = C.sob i u := rfl

end Piece

end RobustWave
