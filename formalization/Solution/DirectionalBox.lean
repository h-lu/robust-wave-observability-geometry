module

public import Solution.AllJetRules

/-! The Lorentz product and wave operator in the common coordinate directions. The connection terms are retained at every base point. -/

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

variable {w v : ℝ × X → Vec n} {A : Potential X n}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
namespace Lorentz
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

namespace Repair
variable {f h l c e k u₀ : ℝ × X → ℝ}

local notation "Loc" m:max b:max c:max => Local (d := m) b c
variable [T2Space X]

omit [MeasurableSpace X] in
theorem Local.temporal (hf : Loc d f z) (hz : z.2 ∈ (chartAt (Vec d) p).source) :
    dt f z = Repair.dir (d := d) p (1,0) f z := by
  obtain ⟨g,hg,he⟩ := hf.extend
  rw [(dt_germ he).eq_of_nhds,(dir_congr he hz (1,0)).eq_of_nhds]
  exact dt_coord hg hz

omit [MeasurableSpace X] [T2Space X] in
theorem Local.spatial (hf : Loc d f z) (hz : z.2 ∈ (chartAt (Vec d) p).source) (v : Vec d) :
    spatialDiff p f (coord p z) v = Repair.dir p (0,v) f z := by
  have hh := ((hf.chart hz).differentiableAt (by simp)).hasFDerivAt
  have he := hh.comp (chartAt (Vec d) p z.2) (f := fun y : Vec d ↦ (z.1,y))
    ((hasFDerivAt_const (𝕜 := ℝ) _ _).prodMk (hasFDerivAt_id _))
  exact DFunLike.congr_fun he.fderiv v

omit [MeasurableSpace X] [T2Space X] [IsManifold (Iₑ d) ∞ X] in
theorem Local.slice (hf : Loc d f z) :
    ContMDiffAt (Iₑ d) Iᵣ ∞ (fun y ↦ f (z.1,y)) z.2 :=
  hf.reg.comp z.2 (contMDiffAt_const.prodMk contMDiffAt_id)

omit [MeasurableSpace X] [T2Space X] in
theorem Local.secondD (hf : Loc d f z) (hz : z.2 ∈ (chartAt (Vec d) p).source) (v w : Vec d) :
    fderiv ℝ (fderiv ℝ (fun y ↦ f (z.1,(chartAt (Vec d) p).symm y)))
      (chartAt (Vec d) p z.2) v w = Repair.dir p (0,v) (Repair.dir p (0,w) f) z := by
  let c := chartAt (Vec d) p
  let F := fun y ↦ f (z.1,c.symm y)
  have he : (fun y ↦ fderiv ℝ F y w) =ᶠ[𝓝 (c z.2)] (fun y ↦ Repair.dir p (0,w) f (z.1,c.symm y)) := by
    have hm := (c.continuousAt_symm (c.map_source hz))
    have hh : Tendsto (fun y ↦ (z.1,c.symm y)) (𝓝 (c z.2)) (𝓝 z) := by
      simpa only [c.left_inv hz,Prod.mk.eta] using
        (tendsto_const_nhds (x := z.1)).prodMk_nhds hm.tendsto
    filter_upwards [hh.eventually hf.eventually_nhds,c.open_target.eventually_mem (c.map_source hz)]
      with y hy hy'
    have hr : Loc d f (z.1,c.symm y) := hy
    have ht := hr.spatial (c.map_target hy') w
    change fderiv ℝ F (c (c.symm y)) w = _ at ht
    rwa [c.right_inv hy'] at ht
  rw [← (hf.dir hz (0,w)).spatial hz]
  change fderiv ℝ (fderiv ℝ F) (c z.2) v w =
    fderiv ℝ (fun y ↦ Repair.dir p (0,w) f (z.1,c.symm y)) (c z.2) v
  rw [← he.fderiv_eq]
  have hF : ContDiffAt ℝ ∞ F (c z.2) := field_reg_at hz hf.slice
  have hd := ((hF.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  rw [(hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) w _)).fderiv]
  simp

def invComp (B : Body d X) (p : X) (i j : Fin d) (z : ℝ × X) :=
  (metric B p (chartAt (Vec d) p z.2))⁻¹ i j

def connection (B : Body d X) (p : X) (i j k : Fin d) (z : ℝ × X) :=
  gamma B p (chartAt (Vec d) p z.2) (axis i) (axis j) k

omit [T2Space X] in
theorem dot_chart (hf : Loc d f z) (hg : Loc d g z) (B : Body d X)
    (hz : z.2 ∈ (chartAt (Vec d) p).source) :
    dot B f g z = ∑ i, ∑ j, invComp B p i j z * Repair.dir p (0,axis j) g z * Repair.dir p (0,axis i) f z := by
  rw [dot,gradDot_chart B hz hf.slice hg.slice]
  simp only [chartGrad,sharp,map_sum,map_smul,smul_eq_mul,invComp,← hf.spatial hz,← hg.spatial hz]
  rfl

omit [T2Space X] in
theorem lap_chart (hf : Loc d f z) (hB : Admissible B)
    (hz : z.2 ∈ (chartAt (Vec d) p).source) :
    spaceLap B f z = ∑ i, ∑ j, invComp B p i j z *
      (Repair.dir p (0,axis i) (Repair.dir p (0,axis j) f) z -
        ∑ k, connection B p i j k z * Repair.dir p (0,axis k) f z) := by
  rw [spaceLap,hB.lap_chart hz hf.slice,chartLap,metricTrace]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [smul_eq_mul,invComp,spaceHess]
  congr 1
  rw [← hf.secondD hz]
  let v := gamma B p (chartAt (Vec d) p z.2) (axis i) (axis j)
  have hh : spatialDiff p f (coord p z) v =
      ∑ k, connection B p i j k z * Repair.dir p (0,axis k) f z := by
    conv_lhs => rw [← sum_axis v]
    simp only [map_sum,map_smul,smul_eq_mul,← hf.spatial hz]
    rfl
  exact congrArg (fun l ↦ fderiv ℝ (fderiv ℝ (fun y ↦ f (z.1,(chartAt (Vec d) p).symm y)))
    (chartAt (Vec d) p z.2) (axis i) (axis j) - l) hh

end Repair

end Lorentz

end RobustWave
