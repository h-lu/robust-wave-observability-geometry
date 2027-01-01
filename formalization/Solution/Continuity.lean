module

public import Solution.Transport
public import Solution.LocalSmooth
public import Mathlib.Topology.Instances.Matrix

/-! Continuity of the frozen differential operators in a single fixed chart. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {H E F W G : Set (ℝ × X)}
    {p : X} {b t : ℝ} {ρ : Vec d → ℝ}

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {x : X} {y : Vec d}

variable [IsManifold (Iₑ d) ∞ X]

variable {A : Type*} [TopologicalSpace A] {a : A} {r u v : A → Vec d}

theorem continuousAt_total {ι G : Type*} [Fintype ι] [TopologicalSpace G]
    [AddCommMonoid G] [ContinuousAdd G] {f : A → ι → G}
    (h : ∀ i, ContinuousAt (fun x ↦ f x i) a) :
    ContinuousAt (fun x ↦ ∑ i, f x i) a :=
  tendsto_finsetSum Finset.univ fun i _ ↦ h i

theorem Admissible.inverse_cont (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (i j : Fin d) : ContinuousAt (fun w ↦ (metric B p w)⁻¹ i j) y := by
  have hM : ContinuousAt (metric B p) y :=
    continuousAt_pi.mpr fun k ↦ continuousAt_pi.mpr fun l ↦ (hB.metric_smooth hy k l).continuousAt
  have hi : ContinuousAt Ring.inverse (metric B p y).det := by
    have he : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext Ring.inverse_eq_inv
    rw [he]
    exact continuousAt_inv₀ (metric_pos B hy).det_pos.ne'
  have hc : ContinuousAt (fun w ↦ (metric B p w)⁻¹) y :=
    (continuousAt_matrix_inv _ hi).comp hM
  exact (continuousAt_pi.mp (continuousAt_pi.mp hc i)) j

theorem Admissible.gamma_cont (hB : Admissible B)
    (hr : ContinuousAt r a) (hy : r a ∈ (chartAt (Vec d) p).target)
    (hu : ContinuousAt u a) (hv : ContinuousAt v a) :
    ContinuousAt (fun s ↦ gamma B p (r s) (u s) (v s)) a := by
  have dg (i j k : Fin d) : ContinuousAt
      (fun s ↦ fderiv ℝ (fun z ↦ metric B p z j k) (r s) (axis i)) a :=
    (((hB.metric_smooth hy j k).fderiv_right (m := 0) (by simp)).continuousAt.comp hr).clm_apply
      continuousAt_const
  have hu' (i : Fin d) : ContinuousAt (fun s ↦ u s i) a :=
    (EuclideanSpace.proj i).continuous.continuousAt.comp hu
  have hv' (i : Fin d) : ContinuousAt (fun s ↦ v s i) a :=
    (EuclideanSpace.proj i).continuous.continuousAt.comp hv
  unfold gamma
  refine continuousAt_total fun i ↦ continuousAt_total fun j ↦
    continuousAt_total fun k ↦ continuousAt_total fun l ↦ ?_
  exact (((((hu' i).mul (hv' j)).mul ((hB.inverse_cont hy k l).comp hr)).mul
    (((dg i j l).add (dg j i l)).sub (dg l i j))).div_const 2).smul continuousAt_const

theorem Admissible.sharp_cont (hB : Admissible B)
    (hr : ContinuousAt r a) (hy : r a ∈ (chartAt (Vec d) p).target)
    {l : A → Vec d →L[ℝ] ℝ} (hl : ContinuousAt l a) :
    ContinuousAt (fun s ↦ sharp B p (r s) (l s)) a := by
  unfold sharp
  refine continuousAt_total fun i ↦ continuousAt_total fun j ↦ ?_
  exact (((hB.inverse_cont hy i j).comp hr).mul
    (hl.clm_apply continuousAt_const)).smul continuousAt_const

omit [IsManifold (Iₑ d) ∞ X] in
theorem Admissible.form_cont (hB : Admissible B)
    (hr : ContinuousAt r a) (hy : r a ∈ (chartAt (Vec d) p).target)
    (hu : ContinuousAt u a) (hv : ContinuousAt v a) :
    ContinuousAt (fun s ↦ gForm B p (r s) (u s) (v s)) a :=
  (((hB.form_smooth hy).continuousAt.comp hr).clm_apply hu).clm_apply hv

set_option synthInstance.maxHeartbeats 100000 in
theorem Admissible.hess_cont (hB : Admissible B)
    {z U V : A → ℝ × Vec d} {f : ℝ × Vec d → ℝ}
    (hz : ContinuousAt z a) (hy : (z a).2 ∈ (chartAt (Vec d) p).target)
    (hu : ContinuousAt U a) (hv : ContinuousAt V a) (hf : ContDiffAt ℝ 2 f (z a)) :
    ContinuousAt (fun s ↦ hess B p f (z s) (U s) (V s)) a := by
  have hc := ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right
    (m := 0) (by norm_num)).continuousAt
  have hg := hB.gamma_cont hz.snd hy hu.snd hv.snd
  have h1 := ((hc.comp hz).clm_apply hu).clm_apply hv
  have h2 := (((hf.fderiv_right (m := 0) (by norm_num)).continuousAt).comp hz).clm_apply
    ((continuousAt_const (y := (0:ℝ))).prodMk_nhds hg)
  apply (h1.sub h2).congr
  filter_upwards [hz.eventually (hf.eventually (by simp))] with s hs
  rw [hess,c2_second hs]
  rfl

end RobustWave
