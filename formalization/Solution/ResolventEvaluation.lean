module

public import Solution.EvaluationRegular
public import Solution.ResolventPowers

/-! The localized resolvent powers admit operator-valued point evaluations of every prescribed finite order. The evaluation convention is independent of the order used. -/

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

open Dirichlet
local notation "Iₘ" => 𝓘(ℝ, Vec (m+1))
local notation "L₂" => Lp (Vec n) 2 B.vol
local notation "Hₙ" => H₀ hB n
variable {p : ℕ} {U : H₀ hB n}


namespace Piece
variable (C : Piece B)

def showAt (i : Fin n) (U : Hₙ) : V → ℝ :=
  readout 0 (value₁ (C.zoom hB i U).val)

theorem showAt_value (i : Fin n) (hk : m+1 ≤ k) (hu : LocalOrder k U) :
    value₁ (C.zoom hB i U).val =ᵐ[μ₊] C.showAt i U := by
  obtain ⟨W,hW⟩ := hu C i
  have hr := Compact.rep (U:=W) ⟨C.K,C.compact,(C.zoom_held i U).congr hW.symm⟩ hk
  have he : Wkp.value k W = value₁ (C.zoom hB i U).val := Lp.ext hW
  unfold showAt readout
  rw [←he]
  filter_upwards [hr.eq,ae_restrict_mem (H).isOpen.measurableSet] with x hx hi
  exact hx.trans (Reflect.positive _ _ (sub_closed hi)).symm

theorem showAt_wall (i : Fin n) (hk : m+1 ≤ k) (hu : LocalOrder k U)
    (hs : Continuous (C.showAt i U)) (x : V) (hx : x 0 = 0) : C.showAt i U x = 0 :=
  trace_point (u:=C.zoom hB i U) hs.continuousOn (C.showAt_value i hk hu) x hx

theorem op_exists (hB : Admissible B) (i : Fin n) (hk : m+2+k ≤ 2*p+2) :
    ∃ A : V → L₂ →L[ℝ] ℝ, ContDiff ℝ k A ∧ ∀ y F, A y F = C.showAt i (resolve hB n p F) y := by
  obtain ⟨T,hT⟩ := chart_resolvent hB p C i
  have ht (F : L₂) : Compact (T F) :=
    ⟨C.K,C.compact,by rw [hT]; exact C.zoom_held i _⟩
  obtain ⟨A,ha,_⟩ := exists_ev ht (by omega) 0
  refine ⟨A,realize_reg ht hk ha,fun y F ↦ ?_⟩
  rw [ha,hT]
  rfl

end Piece

namespace Dirichlet
def Regular (U : Hₙ) := ∀ p, ∃ F, U = resolve hB n p F

theorem Regular.orders (hU : Regular U) (k : ℕ) : LocalOrder k U := by
  obtain ⟨F,rfl⟩ := hU k
  exact (resolve_order k F).weaken (by omega)

theorem Regular.showAt (hU : Regular U) (C : Piece B) (i : Fin n) : reg (C.showAt i U) := by
  apply contDiff_infty.mpr
  intro k
  obtain ⟨F,hF⟩ := hU (m+k)
  obtain ⟨A,ha,he⟩ := C.op_exists hB i (p:=m+k) (k:=k) (by omega)
  rw [hF,show C.showAt i (resolve hB n (m+k) F) = (fun y ↦ A y F) from
    funext fun y ↦ (he y F).symm]
  exact ha.clm_apply contDiff_const

theorem Regular.zero (hU : Regular U) (C : Piece B) (i : Fin n)
    (y : V) (hy : y 0 = 0) : C.showAt i U y = 0 :=
  C.showAt_wall i (le_refl _) (hU.orders _) (hU.showAt C i).continuous y hy

end Dirichlet

end RobustWave
