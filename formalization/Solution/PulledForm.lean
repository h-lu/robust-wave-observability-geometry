module

public import Solution.Plateau
public import Solution.PieceComparison

/-! The weak form of the cutoff component on the half-space equals a global manifold integral. The derivative of the second cutoff never enters on the support of the first. -/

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

open TauCeti TauCeti.PDE TopologicalSpace
open scoped Matrix NNReal Distributions
variable {C : Piece B} {hB : Admissible B} {f : Vec (m+1) → ℝ}
    {A : Vec (m+1) → Matrix (Fin (m+1)) (Fin (m+1)) ℝ}
    [T2Space X] [BorelSpace X]

theorem Piece.restrict_integral (C : Piece B) (hB : Admissible B) {g : X → ℝ}
    (hc : Continuous g) (hs : ∀ x ∈ interior B.D, x ∉ C.P.ψ '' (C.Ω : Set V) → g x = 0) :
    (∫ x, g x ∂B.vol) = ∫ y in (C.Ω : Set V), areaFactor B C.P.ψ y * g (C.P.ψ y) := by
  rw [C.chart_integral hB hc]
  apply Eq.symm
  exact setIntegral_eq_integral_of_ae_compl_eq_zero (hB.volumeFacts.supported.mono hs)

omit [T2Space X] [BorelSpace X] in
theorem Piece.grad_off (C : Piece B) (a g : X → ℝ) (hx : x ∉ tsupport C.χ) :
    gradDot B a (C.χ * g) x = 0 := by
  have h : x ∉ tsupport (C.χ * g) := fun h ↦ hx (tsupport_mul_subset_left h)
  rw [gradDot_symm,gradDot_congr_left B (notMem_tsupport_iff_eventuallyEq.mp h)]
  simp [gradDot,Function.comp_def]

namespace Plateau
variable (R : Plateau C)

omit [BorelSpace X] in
theorem grad_coord (hf : ContDiff ℝ ∞ f) (i : Fin n) (hu : Test B u) (hy : y ∈ C.P.e.source) :
    matrixBilinearForm (C.P.coeff y) (gradient f y) (gradient (C.localize i u) y) =
      areaFactor B C.P.ψ y * gradDot B (R.push f) (C.χ * compReal i u) (C.P.ψ y) := by
  by_cases h : C.P.ψ y ∈ tsupport C.χ
  · have ha := (R.smooth hf) (C.P.ψ y)
    have hg := (C.reg.mul (compReal_smooth i hu.1)) (C.P.ψ y)
    have he : gradient f y = gradient (R.push f ∘ C.P.ψ) y := by
      rw [gradient,gradient,(R.on_support hy h f).fderiv_eq]
    rw [he]
    exact C.P.coeff_gradient hy ha hg
  have he : C.localize i u =ᶠ[𝓝 y] 0 := by
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto
      (C.P.ψ.continuousAt (C.P.src.symm ▸ hy))] with z hz
    change C.χ (C.P.ψ z) = 0 at hz
    simp [Piece.localize,hz]
  have hz : gradient (C.localize i u) y = 0 := by
    rw [gradient,he.fderiv_eq]
    simp
  rw [C.grad_off _ _ h,hz,map_zero,mul_zero]

theorem form_eq (hB : Admissible B) (hA : EqOn A C.P.coeff C.K) (i : Fin n)
    (u : Core hB n) (φ : 𝓓(upper m, ℝ)) :
    energyFormH1 A 0 0 (C.full i u).val (W1p.ofTestFunctionₗ volume (upper m) 2 φ) =
      ∫ x, gradDot B (R.push φ) (C.χ * compReal i u.rep) x ∂B.vol := by
  have hh := (hB.gradDot_smooth (R.smooth φ.contDiff)
    (C.reg.mul (compReal_smooth i u.test.1))).continuous
  rw [C.full_energy,C.restrict_integral hB hh (fun x hx he ↦ C.grad_off _ _
    (fun h ↦ he (C.visible_supp hx h)))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem C.Ω.isOpen.measurableSet] with y hy
  rw [hA (C.sub hy),R.grad_coord φ.contDiff i u.test (C.loc (C.sub hy))]

end Plateau

end RobustWave
