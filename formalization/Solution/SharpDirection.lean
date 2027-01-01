module

public import Solution.LightPencil
public import Solution.WallMultiplier

/-! Identification of the sharp vector and its Lorentz and positive norms in any regular chart. -/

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

theorem fderiv_dir (B : Body d X) (ha : Reg d a) (hz : z.2 ∈ (chartAt (Vec d) p).source)
    (u : ℝ × Vec d) :
    fderiv ℝ (localField p a) (coord (d := d) p z) u =
    gForm B p (coord p z).2 (dir B p a z).2 u.2 - (dir B p a z).1*u.1 := by
  have hy : (coord (d := d) p z).2 ∈ (chartAt (Vec d) p).target :=
    (chartAt (Vec d) p).map_source hz
  have he : u = u.1 • ((1:ℝ),(0:Vec d)) + (0,u.2) := by simp [Prod.smul_mk,Prod.mk_add_mk]
  change fderiv ℝ (a ∘ decode p) (coord (d := d) p z) u = _
  conv_lhs => rw [he,map_add,map_smul,smul_eq_mul,← dt_coord ha hz,chart_dx ha hy]
  simp only [dir,chartGrad,coord,sharp_apply B ((chartAt (Vec d) p).map_source hz)]
  ring

theorem dir_nonzero (B : Body d X) (ha : Reg d a)
    (hn : fderiv ℝ (localField z.2 a) (coord (d := d) z.2 z) ≠ 0) :
    dir B z.2 a z ≠ 0 := by
  intro he
  apply hn
  exact ContinuousLinearMap.ext fun u ↦ by
    simp [fderiv_dir B ha (mem_chart_source _ _) u,he]

theorem dir_congr (B : Body d X) (ha : Reg d a) (hg : Reg d g)
    (he : fderiv ℝ (localField z.2 a) (coord (d := d) z.2 z) =
      fderiv ℝ (localField z.2 g) (coord (d := d) z.2 z)) :
    dir B z.2 a z = dir B z.2 g z := by
  have he' (u : ℝ × Vec d) := DFunLike.congr_fun he u
  simp only [fderiv_dir B ha (mem_chart_source _ _),fderiv_dir B hg (mem_chart_source _ _)] at he'
  exact Prod.ext (by simpa using he' (1,0))
    (gForm_ext B (mem_chart_target _ _) fun u ↦ by simpa [coord] using he' (0,u))

theorem cone_dir (B : Body d X) (ha : Reg d a) (hz : z.2 ∈ (chartAt (Vec d) p).source) :
    cone B p (coord p z).2 (dir B p a z) = G B a a z := by
  rw [G,dot,gradDot_chart B hz (space_reg ha z.1 z.2) (space_reg ha z.1 z.2)]
  simp only [cone,dir,chartGrad,coord,sharp_apply B ((chartAt (Vec d) p).map_source hz)]
  ring

theorem size_dir (B : Body d X) (ha : Reg d a) (hz : z.2 ∈ (chartAt (Vec d) p).source) :
    size B p (coord p z).2 (dir B p a z) = power B a z := by
  rw [power,dot,gradDot_chart B hz (space_reg ha z.1 z.2) (space_reg ha z.1 z.2)]
  simp only [size,dir,chartGrad,coord,sharp_apply B ((chartAt (Vec d) p).map_source hz),neg_sq]

theorem self_dir (B : Body d X) (ha : Reg d a) (hz : z.2 ∈ (chartAt (Vec d) p).source) :
    fderiv ℝ (localField p a) (coord (d := d) p z) (dir B p a z) = G B a a z := by
  rw [fderiv_dir B ha hz,← cone_dir B ha hz,cone,sq]
end Lorentz

end RobustWave
