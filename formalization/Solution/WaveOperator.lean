module

public import Solution.EnergyBalance

/-! The spacetime wave operator of the paper and its smoothness, including all boundary faces. -/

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


def spaceLap (B : Body d X) (W : ℝ × X → E) (z : ℝ × X) :=
  lap B (fun y ↦ W (z.1,y)) z.2

def waveOp (B : Body d X) (W : ℝ × X → E) (z : ℝ × X) :=
  dt (dt W) z - spaceLap B W z

omit [MeasurableSpace X] in
theorem spatialDiff_second (h : ContMDiff (Iₛ d) 𝓘(ℝ,E) ∞ W)
    {r : ℝ × Vec d} (hr : r.2 ∈ (chartAt (Vec d) p).target) (v w : Vec d) :
    fderiv ℝ (fderiv ℝ (fun y ↦ W (r.1,(chartAt (Vec d) p).symm y))) r.2 v w =
      fderiv ℝ (spatialDiff p W) r (0,v) w := by
  have hf := ((spatialDiff_reg h hr).differentiableAt (by simp)).hasFDerivAt
  have he := hf.comp r.2 (f := fun y : Vec d ↦ (r.1,y)) ((hasFDerivAt_const (𝕜 := ℝ)
    r.1 r.2).prodMk (hasFDerivAt_id r.2))
  exact DFunLike.congr_fun (DFunLike.congr_fun he.fderiv v) w

theorem Admissible.spaceLap_reg (hB : Admissible B)
    (h : ContMDiff (Iₛ d) 𝓘(ℝ,E) ∞ W) : ContMDiff (Iₛ d) 𝓘(ℝ,E) ∞ (spaceLap B W) := by
  intro z
  let c := chartAt (Vec d) z.2
  have he := mem_chart_source (Vec d) z.2
  have hy := c.map_source he
  let D := spatialDiff (d := d) z.2 W
  let g := fun y : ℝ × Vec d ↦ metricTrace B z.2 y.2
    (fun v w ↦ fderiv ℝ D y (0,v) w - D y (gamma B z.2 y.2 v w))
  have hg : ContDiffAt ℝ ∞ g (coord z.2 z) := by
    have hd := spatialDiff_reg h (r := coord z.2 z) hy
    have hd' := hd.fderiv_right (m := ∞) (by simp)
    unfold g metricTrace
    refine ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ?_
    exact ((hB.inverse_smooth hy i j).comp (coord (d := d) z.2 z) (f := Prod.snd) contDiffAt_snd).smul
      (((hd'.clm_apply contDiffAt_const).clm_apply contDiffAt_const).sub
        (hd.clm_apply ((hB.gamma_reg hy _ _).comp (coord (d := d) z.2 z) (f := Prod.snd) contDiffAt_snd)))
  have hh : ContMDiffAt (Iₛ d) 𝓘(ℝ,E) ∞ g (coord z.2 z) := by
    simpa +instances only [← modelWithCornersSelf_prod,chartedSpaceSelf_prod,contMDiffAt_iff_contDiffAt]
      using hg
  apply (hh.comp z (coord_regular he)).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (c.open_source.eventually_mem he)] with r hr
  rw [spaceLap,hB.lap_chart hr (space_reg h r.1 _)]
  simp only [g,D,Function.comp_apply,chartLap,metricTrace,spaceHess,Function.comp_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hh := spatialDiff_second h (r := coord z.2 r) (c.map_source hr) (axis i) (axis j)
  simp only [coord] at hh ⊢
  rw [hh]
  rfl

theorem Admissible.waveOp_reg (hB : Admissible B)
    (h : ContMDiff (Iₛ d) 𝓘(ℝ,E) ∞ W) : ContMDiff (Iₛ d) 𝓘(ℝ,E) ∞ (waveOp B W) :=
  (dt_reg (dt_reg h)).sub (hB.spaceLap_reg h)

end RobustWave
