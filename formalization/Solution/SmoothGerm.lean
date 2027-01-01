module

public import Solution.CriticalObservability
public import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! Germs on the actual Lorentz product. Smoothness is required on a neighborhood of the point, so local denominators can be used without a global nonvanishing premise. -/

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

def Local (f : ℝ × X → ℝ) (z : ℝ × X) := ∀ᶠ y in 𝓝 z, ContMDiffAt (Iₛ d) Iᵣ ∞ f y

namespace Local
omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X]
theorem of_reg (hf : Reg d f) : Local (d := d) f z := Eventually.of_forall hf

theorem reg (hf : Local (d := d) f z) : ContMDiffAt (Iₛ d) Iᵣ ∞ f z := hf.self_of_nhds

theorem const (c : ℝ) : Local (d := d) (fun _ ↦ c) z := of_reg contMDiff_const

theorem one : Local (d := d) (1 : ℝ × X → ℝ) z := const 1

theorem add (hf : Local (d := d) f z) (hg : Local (d := d) g z) : Local (d := d) (f+g) z := by
  filter_upwards [hf,hg] with y h₁ h₂
  exact h₁.add h₂

theorem sub (hf : Local (d := d) f z) (hg : Local (d := d) g z) : Local (d := d) (f-g) z := by
  filter_upwards [hf,hg] with y h₁ h₂
  exact h₁.sub h₂

theorem mul (hf : Local (d := d) f z) (hg : Local (d := d) g z) : Local (d := d) (f*g) z := by
  filter_upwards [hf,hg] with y h₁ h₂
  exact h₁.mul h₂

theorem smul (hf : Local (d := d) f z) (a : ℝ) : Local (d := d) (a • f) z := (const a).mul hf

theorem pow (hf : Local (d := d) f z) (m : ℕ) : Local (d := d) (f^m) z := by
  induction m with
  | zero => rw [pow_zero]; exact one
  | succ _ ih => rw [pow_succ]; exact ih.mul hf

theorem neg (hf : Local (d := d) f z) : Local (d := d) (-f) z := by simpa using hf.smul (-1)

theorem inv (hf : Local (d := d) f z) (h : f z ≠ 0) : Local (d := d) f⁻¹ z := by
  filter_upwards [hf,hf.reg.continuousAt.eventually_ne h] with y hy hn
  exact hy.inv₀ hn

theorem div (hf : Local (d := d) f z) (hg : Local (d := d) g z) (h : g z ≠ 0) : Local (d := d) (f/g) z := by
  rw [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

theorem post (hf : Local (d := d) f z) {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) : Local (d := d) (l ∘ f) z := by
  filter_upwards [hf] with y hy
  exact ((contMDiff_iff_contDiff.mpr hl) _).comp y hy

theorem congr (hf : Local (d := d) f z) (h : f =ᶠ[𝓝 z] g) : Local (d := d) g z := by
  filter_upwards [hf,h.eventually_nhds] with y hy h'
  exact hy.congr_of_eventuallyEq (show f =ᶠ[𝓝 y] g from h').symm

end Local

omit [IsManifold (Iₑ d) ∞ X] in
theorem G_germ_left (B : Body d X) (he : f =ᶠ[𝓝 z] g) (h : ℝ × X → ℝ) :
    G B f h z = G B g h z := by
  have hh : (fun x ↦ f (z.1,x)) =ᶠ[𝓝 z.2] (fun x ↦ g (z.1,x)) :=
    he.comp_tendsto (continuousAt_const.prodMk continuousAt_id).tendsto
  rw [G,G,(dt_germ he).eq_of_nhds,dot,dot,gradDot_congr_left B hh]

theorem G_germ (B : Body d X) (he : f =ᶠ[𝓝 z] g) (he' : h =ᶠ[𝓝 z] l) :
    G B f h =ᶠ[𝓝 z] G B g l := by
  filter_upwards [he.eventually_nhds,he'.eventually_nhds] with y hy hy'
  rw [G_germ_left B (z := y) hy,G_symm,G_germ_left B (z := y) hy',G_symm]

omit [IsManifold (Iₑ d) ∞ X] in
theorem box_germ (B : Body d X) (he : f =ᶠ[𝓝 z] g) : box B f =ᶠ[𝓝 z] box B g := by
  filter_upwards [he.eventually_nhds] with y hy
  have he' : f =ᶠ[𝓝 y] g := hy
  have hh : (fun x ↦ f (y.1,x)) =ᶠ[𝓝 y.2] (fun x ↦ g (y.1,x)) :=
    he'.comp_tendsto (continuousAt_const.prodMk continuousAt_id).tendsto
  rw [box,box,(dt_germ (dt_germ he')).eq_of_nhds,spaceLap,spaceLap,lap_germ B hh]

variable [T2Space X]

omit [MeasurableSpace X] in
theorem Local.extend (hf : Local (d := d) f z) : ∃ g, Reg d g ∧ f =ᶠ[𝓝 z] g := by
  obtain ⟨χ,hχ⟩ := bump_at (d := d) (P := fun x ↦ ContMDiffAt (Iₛ d) Iᵣ ∞ f x) hf
  refine ⟨_,bump_cut χ hχ,?_⟩
  filter_upwards [χ.eventuallyEq_one] with x hx
  simp [hx]

theorem Local.form (hf : Local (d := d) f z) (hg : Local (d := d) g z) (hB : Admissible B) :
    Local (d := d) (G B f g) z := by
  obtain ⟨a,ha,he⟩ := hf.extend
  obtain ⟨r,hr,he'⟩ := hg.extend
  exact (Local.of_reg (G_reg hB ha hr)).congr (G_germ B he he').symm

theorem Local.wave (hf : Local (d := d) f z) (hB : Admissible B) : Local (d := d) (box B f) z := by
  obtain ⟨a,ha,he⟩ := hf.extend
  exact (Local.of_reg (box_reg hB ha)).congr (box_germ B he).symm

end Repair

end Lorentz

end RobustWave
