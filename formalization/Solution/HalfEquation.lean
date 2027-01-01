module

public import Solution.HalfDirections
public import TauCeti.Analysis.PDE.Regularity.DifferentiatedEquation

/-! A compactly supported Dirichlet equation in a half-space. The weak equation determines its nondivergence form almost everywhere. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace WallSobolev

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


structure Medium (a : V → Matrix I I ℝ) : Prop where
  smooth : ∀ i j, reg (fun x ↦ a x i j)
  elliptic : ∃ l L c, UniformlyEllipticOn univ a l L ∧
    LipschitzWith c (fun x ↦ matrixBilinearForm (a x))

def Equation (a : V → Matrix I I ℝ) (w : H1) (f : V → ℝ) :=
  ∀ φ : 𝓓(H, ℝ), energyFormH1 a 0 0 w (W1p.ofTestFunctionₗ volume H 2 φ) =
    ∫ x in (H : Set V), f x * φ x

def dd (f : V → ℝ) (i : I) (x : V) := fderiv ℝ f x (e i)

theorem dd_smooth (hf : reg f) (i : I) : reg (dd f i) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem Medium.positive (ha : Medium a) (x : V) (i : I) : 0 < a x i i := by
  obtain ⟨l,L,c,he,_⟩ := ha.elliptic
  have hh := he.lower_bound (mem_univ x) (e i)
  have hu := he.pos
  simpa [Matrix.toQuadraticForm'_apply,Matrix.mulVec,dotProduct,EuclideanSpace.basisFun_apply,
    Pi.single_apply] using hu.trans_le (by simpa using hh :
      l ≤ (a x).toQuadraticForm' (e i))

theorem fundamental (hf : MemLp f 2 μ₊) (hg : MemLp g 2 μ₊)
    (he : ∀ φ : 𝓓(H,ℝ), (∫ x in (H : Set V), f x * φ x) = -∫ x in (H : Set V), g x * φ x) :
    ∀ᵐ x ∂μ₊, f x + g x = 0 := by
  rw [ae_restrict_iff' (H).isOpen.measurableSet]
  refine (H).isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (f:=fun x ↦ f x + g x)
    (locallyIntegrableOn_of_locallyIntegrable_restrict ((hf.add hg).locallyIntegrable (by simp))) ?_
  intro p hp hc hs
  let φ : 𝓓(H,ℝ) := ⟨p,hp,hc,hs⟩
  have hh := memLp_testFunction (mu:=volume) 2 φ
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=(H : Set V))
    (fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs h)),zero_smul])]
  simp only [smul_eq_mul]
  simp_rw [mul_comm (p _) (_+_),add_mul]
  refine (integral_add (hf.integrable_mul hh) (hg.integrable_mul hh)).trans ?_
  exact add_eq_zero_iff_eq_neg.mpr (he φ)

end WallSobolev

end RobustWave
