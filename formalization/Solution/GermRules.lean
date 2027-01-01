module

public import Solution.SmoothGerm

/-! Product and exponential identities for smooth germs. No condition on a trial field outside its neighborhood of definition. -/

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

theorem Local.mul_form (hf : Loc d f z) (hg : Loc d g z) (B : Body d X) (r : ℝ × X → ℝ) :
    G B (f*g) r z = f z * G B g r z + g z * G B f r z := by
  obtain ⟨a,ha,he⟩ := hf.extend
  obtain ⟨l,hl,he'⟩ := hg.extend
  rw [G_germ_left B (he.mul he'), G_mul B ha hl, he.eq_of_nhds,he'.eq_of_nhds,
    G_germ_left B he,G_germ_left B he']

theorem Local.mul_wave (hf : Loc d f z) (hg : Loc d g z) (B : Body d X) :
    box B (f*g) z = f z * box B g z + g z * box B f z + 2 * G B f g z := by
  obtain ⟨a,ha,he⟩ := hf.extend
  obtain ⟨l,hl,he'⟩ := hg.extend
  rw [(box_germ B (he.mul he')).eq_of_nhds, box_mul B ha hl, he.eq_of_nhds,he'.eq_of_nhds,
    (box_germ B he).eq_of_nhds,(box_germ B he').eq_of_nhds,(G_germ B he he').eq_of_nhds]

theorem Local.add_form (hf : Loc d f z) (hg : Loc d g z) (B : Body d X) (r : ℝ × X → ℝ) :
    G B (f+g) r z = G B f r z + G B g r z := by
  obtain ⟨a,ha,he⟩ := hf.extend
  obtain ⟨l,hl,he'⟩ := hg.extend
  rw [G_germ_left B (he.add he'), G_germ_left B he,G_germ_left B he']
  have hh : G B ((a+l)-l) r z = G B (a+l) r z - G B l r z := by
    unfold G
    rw [dot_sub B (ha.add hl) hl,dt_diff (ha.add hl) hl,Pi.sub_apply]
    ring
  rw [add_sub_cancel_right] at hh
  exact sub_eq_iff_eq_add.mp hh.symm

theorem Local.add_wave (hf : Loc d f z) (hg : Loc d g z) (B : Body d X) :
    box B (f+g) z = box B f z + box B g z := by
  obtain ⟨a,ha,he⟩ := hf.extend
  obtain ⟨l,hl,he'⟩ := hg.extend
  rw [(box_germ B (he.add he')).eq_of_nhds,
    (box_germ B he).eq_of_nhds,(box_germ B he').eq_of_nhds]
  have hh := congrFun (box_diff B (ha.add hl) hl) z
  rw [add_sub_cancel_right,Pi.sub_apply] at hh
  exact sub_eq_iff_eq_add.mp hh.symm

theorem Local.exp_form (hf : Loc d f z) (B : Body d X) (r : ℝ × X → ℝ) :
    G B (Real.exp ∘ f) r z = Real.exp (f z) * G B f r z := by
  obtain ⟨a,ha,he⟩ := hf.extend
  rw [G_germ_left B (he.fun_comp Real.exp), G_post B ha Real.contDiff_exp, Real.deriv_exp,
    he.eq_of_nhds,G_germ_left B he]

theorem Local.exp_wave (hf : Loc d f z) (B : Body d X) :
    box B (Real.exp ∘ f) z = Real.exp (f z) * box B f z + Real.exp (f z) * G B f f z := by
  obtain ⟨a,ha,he⟩ := hf.extend
  rw [(box_germ B (he.fun_comp Real.exp)).eq_of_nhds,box_post B ha Real.contDiff_exp,
    Real.deriv_exp, Real.deriv_exp,he.eq_of_nhds,
    (box_germ B he).eq_of_nhds,(G_germ B he he).eq_of_nhds]

end Repair

end Lorentz

end RobustWave
