module

public import Solution.PositiveGauge

/-! Weighted derivatives of the real moving core and its transition on a fixed smooth cutoff. -/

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


section
omit [MeasurableSpace X] [T2Space X]

omit [IsManifold (Iₑ d) ∞ X] in
theorem Jets.parameter (T : Track d X W) {a : ι → ℝ} (ha : Grade W e₁ c₁ a) :
    Jets T e₁ c₁ (fun i _ ↦ a i) := by
  intro m
  have hs : T.smooth (fun i _ ↦ a i) := Eventually.of_forall fun _ ↦ Local.const _
  cases m with
  | zero => exact ⟨hs,ha⟩
  | succ m =>
    refine Bound.grow hs ha fun v ↦ ?_
    rw [show T.next v (fun i _ ↦ a i) = 0 by funext i; exact dir_const _ _ _]
    exact Bound.zero T _ _ m

theorem Jets.weight_exp (hf : Jets T 0 false F)
    (hp : Grade W e₁ c₁ (fun i ↦ Real.exp (T.get F i))) :
    Jets T e₁ c₁ (fun i ↦ Real.exp ∘ F i) := by
  have hs : T.smooth (fun i ↦ Real.exp ∘ F i) :=
    hf.reg.mono fun i hi ↦ hi.post Real.contDiff_exp
  intro m
  induction m with
  | zero => exact ⟨hs,hp⟩
  | succ m ih =>
    refine Bound.grow hs hp fun v ↦ ?_
    have hh := ih.mul (hf.next v m)
    rw [add_zero,Bool.or_false] at hh
    apply hh.congr
    filter_upwards [hf.reg,T.source] with i hi hp'
    filter_upwards [hi.eventually_nhds,patch hp'] with y hy hy'
    exact (dir_exp hy hy' v).symm

theorem Jets.scaled (T : Track d X W) {a : ι → ℝ} (ha : Grade W e₁ c₁ a) (hf : Loc d f T.limit) :
    Jets T e₁ c₁ (fun i ↦ a i • f) := by
  simpa only [add_zero,Bool.or_false] using! (Jets.parameter T ha).mul (Jets.fixed T hf)

end

namespace Core

theorem value_rates (hB : Admissible B) (hr : Loc d r T.limit)
    (hn : Dirichlet.denom B r T.limit ≠ 0) (hf : Jets T 0 false F)
    (hp : Grade W e₁ c₁ (T.get fun i ↦ value B r (F i))) :
    Jets T e₁ c₁ (fun i ↦ value B r (F i)) :=
  (rates hB hr hn hf).1.weight_exp hp

theorem clip_defect (hB : Admissible B) (hr : Loc d r T.limit)
    (hn : Dirichlet.denom B r T.limit ≠ 0) (hf : Jets T 0 false F)
    (hp : Grade W 1 true (T.get fun i ↦ value B r (F i))) (hg : Loc d g T.limit) :
    Jets T 1 true (fun i ↦ defect B (r * (g * value B r (F i))) (background B r (F i))) := by
  have hu := (Jets.fixed T hr).mul ((Jets.fixed T hg).mul (value_rates hB hr hn hf hp))
  exact (hu.wave hB).sub ((rates hB hr hn hf).2.mul hu)

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem plateau (B : Body d X) (r : ℝ × X → ℝ) {l : ℝ} (hf : f =ᶠ[𝓝 z] fun _ ↦ l) :
    value B r f z = Real.exp l * value B r 0 z := by
  have hc (m : ℝ) : G B (fun _ ↦ m) r z = 0 := by
    simp [G,dot,gradDot,Function.comp_def,dt]
  have ha : amend B r f z = amend B r 0 z := by
    simp only [amend,Pi.mul_apply,Pi.add_apply,G_germ_left B hf,hc,show (0 : ℝ × X → ℝ) =
      (fun _ ↦ 0) from rfl]
  simp only [value,Function.comp_apply,exponent,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,
    ha,hf.eq_of_nhds,←Real.exp_add,zero_sub]
  rw [sub_eq_add_neg]

end Core

end Lorentz.Repair

end RobustWave
