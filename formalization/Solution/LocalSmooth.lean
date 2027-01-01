module

public import Solution.Atlas

/-! Local regularity between the frozen product model and ordinary spatial coordinates. -/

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

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {f : ℝ × X → ℝ}

/-- Coordinates keeping the time variable unchanged. -/
def coord (p : X) (z : ℝ × X) := (z.1,chartAt (Vec d) p z.2)
def decode (p : X) (z : ℝ × Vec d) := (z.1,(chartAt (Vec d) p).symm z.2)

omit [MeasurableSpace X] in
theorem decode_regular {z : ℝ × Vec d} (hz : z.2 ∈ (chartAt (Vec d) p).target) :
    ContMDiffAt (Iₛ d) (Iₛ d) ∞ (decode p) z :=
  contMDiffAt_fst.prodMk ((contMDiffOn_chart_symm.contMDiffAt ((chartAt (Vec d) p).open_target.mem_nhds hz)).comp z contMDiffAt_snd)

omit [MeasurableSpace X] in
theorem coord_regular {z : ℝ × X} (hz : z.2 ∈ (chartAt (Vec d) p).source) :
    ContMDiffAt (Iₛ d) (Iₛ d) ∞ (coord (d := d) p) z :=
  contMDiffAt_fst.prodMk ((contMDiffOn_chart.contMDiffAt ((chartAt (Vec d) p).open_source.mem_nhds hz)).comp z contMDiffAt_snd)

omit [MeasurableSpace X] in
theorem local_regular {z : ℝ × Vec d} (hz : z.2 ∈ (chartAt (Vec d) p).target)
    (hf : ContMDiffAt (Iₛ d) 𝓘(ℝ, ℝ) ∞ f (decode p z)) :
    ContDiffAt ℝ ∞ (localField p f) z := by
  change ContDiffAt ℝ ∞ (f ∘ decode p) z
  have hh := hf.comp z (decode_regular hz)
  simpa +instances only [← modelWithCornersSelf_prod,chartedSpaceSelf_prod,contMDiffAt_iff_contDiffAt]
    using hh

omit [MeasurableSpace X] in
theorem coord_regular_comp {z : ℝ × X} {g : ℝ × Vec d → ℝ}
    (hz : z.2 ∈ (chartAt (Vec d) p).source)
    (hg : ContDiffAt ℝ ∞ g (coord (d := d) p z)) :
    ContMDiffAt (Iₛ d) 𝓘(ℝ, ℝ) ∞ (g ∘ coord p) z := by
  have hh : ContMDiffAt (Iₛ d) 𝓘(ℝ, ℝ) ∞ g (coord (d := d) p z) := by
    simpa +instances only [← modelWithCornersSelf_prod,chartedSpaceSelf_prod,contMDiffAt_iff_contDiffAt]
      using hg
  exact hh.comp z (coord_regular hz)

omit [IsManifold (Iₑ d) ∞ X] in
theorem Smooth.regular (hf : Smooth B b f) {z : ℝ × X} (hz : z ∈ J b ×ˢ B.D) :
    ContMDiffAt (Iₛ d) 𝓘(ℝ, ℝ) ∞ f z := by
  obtain ⟨U,ho,hu,hf'⟩ := hf
  exact hf'.contMDiffAt (ho.mem_nhds (hu hz))

theorem Smooth.local_regular (hf : Smooth B b f) {z : ℝ × X} (hz : z ∈ J b ×ˢ B.D)
    (hp : z.2 ∈ (chartAt (Vec d) p).source) :
    ContDiffAt ℝ ∞ (localField p f) (coord (d := d) p z) := by
  apply RobustWave.local_regular ((chartAt (Vec d) p).map_source hp)
  simpa only [decode,coord,(chartAt (Vec d) p).left_inv hp] using hf.regular hz

theorem Smooth.preferred (hf : Smooth B b f) {z : ℝ × X} (hz : z ∈ J b ×ˢ B.D) :
    ContDiffAt ℝ ∞ (localField z.2 f) (coord (d := d) z.2 z) :=
  hf.local_regular hz (mem_chart_source _ _)

end RobustWave
