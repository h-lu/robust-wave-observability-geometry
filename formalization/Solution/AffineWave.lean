module

public import Solution.OpticalReflection

/-! Linear dependence of the wave operator and the first Lorentz covector on real scalar parameters. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Lorentz.Repair

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w u' v : ℝ × X → ℝ}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

variable {f h l c e k u₀ : ℝ × X → ℝ}

local notation "Loc" m:max b:max c:max => Local (d := m) b c
variable [T2Space X]

variable {ι : Type*} {R : Scale ι} {W : Weight R}
  {e₁ e₂ e₃ : ℤ} {c₁ c₂ : Bool} {m n₀ : ℕ}
variable {F H U₀ A₀ V₀ C D R₀ D₀ E₀ W₀ : Family ι X}

variable {T : Track d X W}


theorem scalar_df (s : ℝ) : deriv (fun x : ℝ ↦ s*x) = fun _ ↦ s := by
  ext x
  simp

theorem Local.scale_form (hf : Loc d f z) (B : Body d X) (g : ℝ × X → ℝ) (s : ℝ) :
    G B (s • f) g z = s * G B f g z := by
  obtain ⟨a,ha,he⟩ := hf.extend
  change G B ((fun x : ℝ ↦ s*x) ∘ f) g z = _
  rw [G_germ_left B (he.fun_comp _),G_germ_left B he,G_post B ha
    (show ContDiff ℝ ∞ (fun x : ℝ ↦ s*x) by fun_prop),scalar_df]

theorem Local.scale_wave (hf : Loc d f z) (B : Body d X) (s : ℝ) :
    box B (s • f) z = s * box B f z := by
  obtain ⟨a,ha,he⟩ := hf.extend
  change box B ((fun x : ℝ ↦ s*x) ∘ f) z = _
  rw [(box_germ B (he.fun_comp _)).eq_of_nhds,(box_germ B he).eq_of_nhds,box_post B ha
    (show ContDiff ℝ ∞ (fun x : ℝ ↦ s*x) by fun_prop),scalar_df,deriv_const,zero_mul,add_zero]

theorem Local.affine_quad (hf : Loc d f z) (hg : Loc d g z) (B : Body d X) (s : ℝ) :
    Q B (f+s • g) z = Q B f z + s * (2 * G B f g z) + s^2 * Q B g z := by
  unfold Q
  rw [hf.add_form (hg.smul _),hg.scale_form,G_symm B f (f+_),
    G_symm B g (f+_),hf.add_form (hg.smul _),hf.add_form (hg.smul _),
    hg.scale_form,hg.scale_form,G_symm B g f]
  ring

omit [T2Space X] in
theorem Local.constant_form (B : Body d X) (z : ℝ × X) (f : ℝ × X → ℝ) (s : ℝ) :
    G B (fun _ ↦ s) f z = 0 := by
  have hh := G_post B (a:=fun _ ↦ (0:ℝ)) contMDiff_const
    (l:=fun _ ↦ s) contDiff_const f z
  rw [deriv_const,zero_mul] at hh
  exact hh

end Lorentz.Repair

end RobustWave
