module

public import Solution.Grades

/-! Coordinate directions in an arbitrary fixed spatial chart, with time unchanged. Formulae only use the germ on that patch. -/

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

open ContinuousLinearMap

def dir (p : X) (v : ℝ × Vec d) (f : ℝ × X → ℝ) (z : ℝ × X) : ℝ :=
  fderiv ℝ (localField p f) (coord p z) v

variable {v₀ : ℝ × Vec d}

omit [T2Space X] [MeasurableSpace X]

omit [IsManifold (Iₑ d) ∞ X] in
theorem patch (hz : z.2 ∈ (chartAt (Vec d) p).source) :
    ∀ᶠ y : ℝ × X in 𝓝 z, y.2 ∈ (chartAt (Vec d) p).source :=
  continuous_snd.continuousAt.eventually ((chartAt (Vec d) p).open_source.mem_nhds hz)

theorem Local.chart (hf : Loc d f z) (hz : z.2 ∈ (chartAt (Vec d) p).source) :
    ContDiffAt ℝ ∞ (localField p f) (coord (d := d) p z) := by
  apply RobustWave.local_regular ((chartAt (Vec d) p).map_source hz)
  simpa only [decode,coord,(chartAt (Vec d) p).left_inv hz] using hf.reg

theorem Local.dir (hf : Loc d f z) (hz : z.2 ∈ (chartAt (Vec d) p).source)
    (v : ℝ × Vec d) : Loc d (Repair.dir p v f) z := by
  filter_upwards [hf.eventually_nhds,patch hz] with y hy hy'
  have hh := (show Local (d := d) f y from hy).chart hy'
  exact coord_regular_comp (g := fun a ↦ fderiv ℝ (localField p f) a v) hy'
    ((hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)

theorem dir_congr (he : f =ᶠ[𝓝 z] g) (hz : z.2 ∈ (chartAt (Vec d) p).source)
    (v : ℝ × Vec d) : dir p v f =ᶠ[𝓝 z] dir p v g := by
  filter_upwards [he.eventually_nhds,patch hz] with y hy hy'
  have hp := decode_regular (z := coord (d := d) p y) ((chartAt (Vec d) p).map_source hy')
  have he' : f =ᶠ[𝓝 (decode p (coord (d := d) p y))] g := by
    simpa only [decode,coord,(chartAt (Vec d) p).left_inv hy'] using
      (show f =ᶠ[𝓝 y] g from hy)
  exact DFunLike.congr_fun (he'.comp_tendsto hp.continuousAt.tendsto).fderiv_eq v

omit [IsManifold (Iₑ d) ∞ X] in
theorem dir_const (p : X) (v : ℝ × Vec d) (c : ℝ) :
    dir p v (fun _ ↦ c) = 0 := by
  ext z
  simp [dir,show localField (d := d) p (fun _ ↦ c) = (fun _ ↦ c) by rfl]

theorem dir_add (hf : Loc d f z) (hg : Loc d g z) (hz : z.2 ∈ (chartAt (Vec d) p).source)
    (v : ℝ × Vec d) : dir p v (f+g) z = dir p v f z + dir p v g z := by
  change fderiv ℝ (localField p f + localField p g) (coord p z) v = _
  rw [fderiv_add ((hf.chart hz).differentiableAt (by simp))
    ((hg.chart hz).differentiableAt (by simp))]
  rfl

theorem dir_mul (hf : Loc d f z) (hg : Loc d g z) (hz : z.2 ∈ (chartAt (Vec d) p).source)
    (v : ℝ × Vec d) : dir p v (f*g) z = f z * dir p v g z + g z * dir p v f z := by
  change fderiv ℝ (localField p f * localField p g) (coord p z) v = _
  rw [fderiv_mul ((hf.chart hz).differentiableAt (by simp))
    ((hg.chart hz).differentiableAt (by simp))]
  simp only [add_apply,smul_apply,smul_eq_mul,dir]
  simp only [localField,coord,(chartAt (Vec d) p).left_inv hz]

theorem dir_inv (hf : Loc d f z) (hne : f z ≠ 0) (hz : z.2 ∈ (chartAt (Vec d) p).source)
    (v : ℝ × Vec d) : dir p v f⁻¹ z = -(f⁻¹ z * (f⁻¹ z * dir p v f z)) := by
  have he : f*f⁻¹ =ᶠ[𝓝 z] 1 := by
    filter_upwards [hf.reg.continuousAt.eventually_ne hne] with y hy
    exact mul_inv_cancel₀ hy
  have hh := (dir_congr he hz v).eq_of_nhds
  rw [dir_mul hf (hf.inv hne) hz,show (1 : ℝ × X → ℝ) = (fun _ ↦ 1) from rfl,
    dir_const,Pi.zero_apply, Pi.inv_apply] at hh
  rw [Pi.inv_apply]
  linear_combination (norm := (field_simp;ring)) (f z)⁻¹ * hh

theorem dir_exp (hf : Loc d f z) (hz : z.2 ∈ (chartAt (Vec d) p).source)
    (v : ℝ × Vec d) : dir p v (Real.exp ∘ f) z = Real.exp (f z) * dir p v f z := by
  change fderiv ℝ (fun x ↦ Real.exp (localField p f x)) (coord p z) v = _
  rw [fderiv_exp ((hf.chart hz).differentiableAt (by simp)),smul_apply]
  simp only [dir,localField,coord,(chartAt (Vec d) p).left_inv hz,smul_eq_mul]

end Repair

end Lorentz

end RobustWave
