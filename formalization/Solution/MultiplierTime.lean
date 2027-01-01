module

public import Solution.RellichVector
public import Solution.WaveOperator

/-! The differentiated multiplier pairing with time-dependent component fields. -/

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

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w v : ℝ × X → Vec n} {A : Potential X n} {φ : X → Vec n}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
namespace RellichField
variable (R : RellichField B)


def directional (U : ℝ × X → ℝ) (z : ℝ × X) :=
  gradDot B R.a (fun x ↦ U (z.1,x)) z.2

theorem directional_cont (hB : Admissible B) (h : ContMDiff (Iₛ d) Iᵣ ∞ U) :
    Continuous (R.directional U) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let c := chartAt (Vec d) z.2
  have he := mem_chart_source (Vec d) z.2
  have hc : ContinuousAt (fun w : ℝ × X ↦ chartGrad B z.2 (R.a ∘ c.symm) (c w.2)) z :=
    (hB.grad_reg (mem_chart_target _ _) (field_reg_at he (R.reg _))).continuousAt.comp
      (x := z) (f := fun w : ℝ × X ↦ c w.2) ((c.continuousAt he).comp continuousAt_snd)
  apply ((spatialDiff_cont h he).clm_apply hc).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (c.open_source.eventually_mem he)] with v hv
  exact (gradDot_symm B R.a _ _).trans
    (gradDot_chart B hv (space_reg h v.1 _) (R.reg _))

theorem directional_deriv (h : ContMDiff (Iₛ d) Iᵣ ∞ U) (x : X) (t : ℝ) :
    HasDerivAt (fun s ↦ R.directional U (s,x)) (R.directional (dt U) (t,x)) t := by
  simp only [directional,gradDot_symm B R.a]
  exact dt_spatialDiff h (mem_chart_target _ x) t _

def pairing (w : ℝ × X → Vec n) (z : ℝ × X) :=
  R.slicePair (fun x ↦ w (z.1,x)) (fun x ↦ dt w (z.1,x)) z.2
def pairingRate (w : ℝ × X → Vec n) (z : ℝ × X) :=
  R.sliceRate (fun x ↦ w (z.1,x)) (fun x ↦ dt w (z.1,x)) (fun x ↦ dt (dt w) (z.1,x)) z.2

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] in
theorem component (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w) (i : Fin n) :
    ContMDiff (Iₛ d) Iᵣ ∞ (compReal i w) :=
  (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).contDiff.contMDiff.comp hw

theorem pairing_cont (hB : Admissible B) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w) :
    Continuous (R.pairing w) := by
  unfold pairing slicePair
  exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul
    ((R.directional_cont hB (component hw i)).mul (component (dt_reg hw) i).continuous)

theorem pairingRate_cont (hB : Admissible B) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w) :
    Continuous (R.pairingRate w) := by
  unfold pairingRate sliceRate rate
  have hv := dt_reg hw
  exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul
    (((R.directional_cont hB (component hv i)).mul (component hv i).continuous).add
      ((R.directional_cont hB (component hw i)).mul (component (dt_reg hv) i).continuous))

theorem pairing_deriv (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w) (x : X) (t : ℝ) :
    HasDerivAt (fun s ↦ R.pairing w (s,x)) (R.pairingRate w (t,x)) t := by
  have h (i : Fin n) := ((R.directional_deriv (component hw i) x t).fun_mul
    (time_hasDeriv (component (dt_reg hw) i) t x)).const_mul 2
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ h i
  simp only [compReal,dt_map _ hw,dt_map _ (dt_reg hw)] at hs
  exact hs

end RellichField

end RobustWave
