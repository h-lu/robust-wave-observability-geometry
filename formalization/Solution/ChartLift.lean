module

public import Solution.HalfBootstrap
public import Solution.LocalRegularity

/-! Lift the localized Dirichlet states to the half-space for the entire energy completion. The support remains fixed in taking the limit. -/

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


namespace Piece
variable (C : Piece B)

def baseLift (hB : Admissible B) (i : Fin n) : H₀ hB n →L[ℝ] C.Space :=
  Core.lift (E:=C.Space) (hB:=hB) (n:=n) (C.sobCLM hB i)

def zoom (hB : Admissible B) (i : Fin n) : H₀ hB n →L[ℝ] H₀₁ :=
  (W1p0.extendByZeroL C.le_upper).comp (C.baseLift hB i)

set_option maxHeartbeats 650000 in
@[simp] theorem zoom_embed (i : Fin n) (u : Core hB n) :
    C.zoom hB i (Core.embed hB n u) = C.full i u := by
  have he := Core.lift_apply (hB:=hB) (n:=n) (E:=C.Space) (C.sobCLM hB i) u
  exact congrArg (fun v : C.Space ↦ W1p0.extendByZeroL C.le_upper v)
    (he.trans (C.sobCLM_apply i u))

theorem zoom_held (i : Fin n) (u : H₀ hB n) :
    Held (value₁ (C.zoom hB i u).val) C.K := by
  rw [zoom,ContinuousLinearMap.comp_apply,W1p0.value_extendByZeroL]
  filter_upwards [coeFn_extendByZeroLpₗᵢ ℝ C.Ω.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr C.le_upper)
    (value₁ (C.baseLift hB i u).val)] with x hx hx'
  rw [hx,indicator_of_notMem (fun h ↦ hx' (C.sub h))]

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem full_grad (i : Fin n) (u : Core hB n) :
    W1p.gradient (C.full i u).val =ᵐ[volume.restrict C.Ω] gradient (C.localize i u.rep) := by
  rw [full,W1p0.gradient_extendByZeroL]
  exact (coeFn_extendByZeroLpₗᵢ_restrict ℝ C.Ω.isOpen.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr C.le_upper) _).trans (C.sob_grad i u)

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem medium (hB : Admissible B) :
    ∃ a, Medium a ∧ EqOn a C.P.coeff C.K := by
  obtain ⟨a,l,L,c,ha,hc,he,hr⟩ := elliptic_extend (d:=m+1) (a:=C.P.coeff)
    C.compact C.P.e.open_source C.loc
    (fun i j y hy ↦ (C.P.coeff_reg hB hy i j).contDiffWithinAt)
    (fun _ hy _ hξ ↦ C.P.coeff_pos hy hξ)
  exact ⟨a,⟨hr,l,L,c,ha,hc⟩,fun _ hy ↦ (he _ hy).eq_of_nhds⟩

end Piece

def LocalOrder (k : ℕ) (U : H₀ hB n) :=
  ∀ (C : Piece B) (i : Fin n), Order k (value₁ (C.zoom hB i U).val)

theorem local_base (hB : Admissible B) (F : Lp (Vec n) 2 B.vol) :
    LocalOrder 2 ((H₀.value hB n).adjoint F) := by
  let w := (H₀.value hB n).adjoint F
  obtain ⟨z,hz,hlz⟩ := mem_closure_iff_seq_limit.mp (Core.dense_embed hB n w)
  choose U h using hz
  have hU : Tendsto (fun j ↦ Core.embed hB n (U j)) atTop (𝓝 w) := hlz.congr fun j ↦ (h j).symm
  intro C i
  obtain ⟨v,W,hl,hW⟩ := Piece.regular_limit F hU C i
  have he := ((C.zoom hB i).continuous.tendsto w).comp hU
  have hv : v = C.zoom hB i w :=
    tendsto_nhds_unique hl (he.congr fun j ↦ C.zoom_embed i (U j))
  refine ⟨W,?_⟩
  erw [Wkp.value_succ 1,Wkp.value_one,hW,hv]

end RobustWave
