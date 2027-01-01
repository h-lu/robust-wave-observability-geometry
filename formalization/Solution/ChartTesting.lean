module

public import Solution.ChartCommute
public import Solution.ChartLift

/-! Transfer the mass and cut commutator integrals using exactly the measure density of the given body. -/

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

omit [SecondCountableTopology X] in
theorem push_integral (hB : Admissible B) (φ : 𝓓(H,ℝ)) {g : X → ℝ} (hg : Continuous g)
    {p : V → ℝ} (hp : ∀ y, R.θ y = 0 → p y = 0)
    (he : ∀ᵐ y ∂volume.restrict C.Ω, R.θ y ≠ 0 →
      p y = R.θ y * (areaFactor B C.P.ψ y * g (C.P.ψ y))) :
    (∫ x, R.push φ x * g x ∂B.vol) = ∫ y in (H : Set V), p y * φ y := by
  rw [C.restrict_integral (g:=fun x ↦ R.push φ x * g x) hB ((R.smooth φ.contDiff).continuous.mul hg)
    (fun x hx ht ↦ mul_eq_zero_of_left (by_contra fun h ↦ ht (R.push_visible hx h)) _),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (H).isOpen.measurableSet
      (SetLike.coe_subset_coe.mpr C.le_upper)
      (fun y hy ↦ mul_eq_zero_of_left (hp y (by_contra fun h ↦
        hy.2 ⟨R.supp (subset_tsupport _ h),hy.1⟩)) _)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem C.Ω.isOpen.measurableSet,he] with y hy hh
  rw [R.on_patch (C.loc (C.sub hy))]
  by_cases h : R.θ y = 0
  · simp [hp y h,h]
  rw [hh h]
  ring

def probe (hB : Admissible B) (i : Fin n) (φ : 𝓓(H,ℝ)) : Core hB n :=
  axisTest hB i (C.reg.mul (R.smooth φ.contDiff))
    (fun _ hx ↦ by rw [Pi.mul_apply,R.push_test_zero hB φ hx,mul_zero])

omit [SecondCountableTopology X] in
theorem source_core (i : Fin n) (φ : 𝓓(H,ℝ)) (U : Core hB n) :
    ⟪Core.valL hB n U,Core.valL hB n (R.probe hB i φ)⟫ =
      ∫ y in (H : Set V), R.source (C.full i U).val y * φ y := by
  rw [L2.inner_def]
  refine (integral_congr_ae ?_).trans (R.push_integral hB φ
    (C.reg.continuous.mul (compReal_smooth i U.test.1).continuous)
    (p:=R.source (C.full i U).val) (fun y hy ↦ by simp [source,hy]) ?_)
  · filter_upwards [U.valL_ae,(R.probe hB i φ).valL_ae] with x hx hx'
    rw [hx,hx',probe,axisTest_rep,onAxis,real_inner_smul_right,axis,
      EuclideanSpace.inner_single_right]
    simp [compReal]
    ring
  filter_upwards [C.full_value i U] with y hy _
  rw [source,hy,Piece.localize]
  simp [compReal]
  ring

omit [SecondCountableTopology X] in
theorem cost_core (S : Plateau C) (hr : ∀ y, R.θ y ≠ 0 → ∀ᶠ z in 𝓝 y, S.θ z = 1)
    (i : Fin n) (φ : 𝓓(H,ℝ)) (U : Core hB n) :
    (∫ x, R.push φ x * cutError B C.χ (compReal i U.rep) x ∂B.vol) =
      ∫ y in (H : Set V), R.cost (S.wide.full i U).val y * φ y := by
  have hg := compReal_smooth i U.test.1
  apply R.push_integral hB φ (cutError_cont hB C.reg hg) (fun y hy ↦ by simp [cost,hy])
  filter_upwards [ae_restrict_mem C.Ω.isOpen.measurableSet,S.wide.full_value i U,
    S.wide.full_grad i U] with y hy hv hd hθ
  have hy' := C.loc (C.sub hy)
  have he := S.wide_eq i U.rep hy' (hr y hθ)
  have he' : gradient (S.wide.localize i U.rep) y = gradient (compReal i U.rep ∘ C.P.ψ) y := by
    rw [gradient,gradient,he.fderiv_eq]
  rw [cost,hv,hd,he.eq_of_nhds,he',C.P.coeff_gradient hy' (C.reg _) (hg _),
    Function.comp_apply,cutError]
  ring

end Plateau

end RobustWave
