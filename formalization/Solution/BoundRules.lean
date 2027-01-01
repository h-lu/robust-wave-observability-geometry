module

public import Solution.GradedJet

/-! Leibniz and reciprocal estimates for local jets. The inverse uses the undifferentiated normalized reciprocal bound only. -/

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

variable {ι : Type*} {R : Scale ι} {W : Weight R}
  {e₁ e₂ e₃ : ℤ} {c₁ c₂ : Bool} {m n₀ : ℕ}
variable {F H U₀ A₀ V₀ C D : Family ι X}

variable {T : Track d X W}

omit [MeasurableSpace X] [T2Space X]

namespace Bound

omit [IsManifold (Iₑ d) ∞ X] in
theorem grow (hr : T.smooth F) (hg : Grade W e₁ c₁ (T.get F))
    (hd : ∀ v : ℝ × Vec d, Bound T e₁ c₁ (T.next v F) m) : Bound T e₁ c₁ F (m+1) :=
  ⟨hr,hg,fun v ↦ (hd v).jet⟩

theorem add (hf : Bound T e₁ c₁ F m) (hh : Bound T e₁ c₁ H m) :
    Bound T e₁ c₁ (F+H) m := by
  induction m generalizing F H with
  | zero => exact ⟨hf.reg.add hh.reg, hf.value.add hh.value⟩
  | succ m ih =>
    refine grow (hf.reg.add hh.reg) (hf.value.add hh.value) fun v ↦ ?_
    apply (ih (hf.next v) (hh.next v)).congr
    filter_upwards [hf.reg,hh.reg,T.source] with i hi hi' hp
    filter_upwards [hi.eventually_nhds,hi'.eventually_nhds,patch hp] with y hy hy' hp'
    exact (dir_add hy hy' hp' v).symm

theorem mul (hf : Bound T e₁ c₁ F m) (hh : Bound T e₂ c₂ H m) :
    Bound T (e₁+e₂) (c₁ || c₂) (F*H) m := by
  induction m generalizing F H with
  | zero => exact ⟨hf.reg.mul hh.reg, hf.value.mul hh.value⟩
  | succ m ih =>
    refine grow (hf.reg.mul hh.reg) (hf.value.mul hh.value) fun v ↦ ?_
    apply ((ih hf.low (hh.next v)).add (ih (hf.next v) hh.low)).congr
    filter_upwards [hf.reg,hh.reg,T.source] with i hi hi' hp
    filter_upwards [hi.eventually_nhds,hi'.eventually_nhds,patch hp] with y hy hy' hp'
    have hj := dir_mul (show Loc d (F i) y from hy) (show Loc d (H i) y from hy') hp' v
    rw [mul_comm (H i y)] at hj
    exact hj.symm

omit [IsManifold (Iₑ d) ∞ X] in
theorem zero (T : Track d X W) (e : ℤ) (c : Bool) (m : ℕ) : Bound T e c 0 m := by
  have hs : T.smooth 0 := Eventually.of_forall (fun _ ↦ Local.const 0)
  induction m with
  | zero => exact ⟨hs,Grade.zero ..⟩
  | succ m ih =>
    refine ⟨hs,Grade.zero ..,fun v ↦ ?_⟩
    rw [show T.next v 0 = 0 by funext i; exact dir_const _ _ 0]
    exact ih.jet

omit [IsManifold (Iₑ d) ∞ X] in
theorem const (T : Track d X W) (a : ℝ) (m : ℕ) :
    Bound T 0 false (fun _ _ ↦ a) m := by
  have hs : T.smooth (fun _ _ ↦ a) := Eventually.of_forall (fun _ ↦ Local.const a)
  cases m with
  | zero => exact ⟨hs,Grade.const ..⟩
  | succ m =>
    refine ⟨hs,Grade.const ..,fun v ↦ ?_⟩
    rw [show T.next v (fun _ _ ↦ a) = 0 by funext i; exact dir_const _ _ a]
    exact (zero T 0 false m).jet

theorem smul (hf : Bound T e₁ c₁ F m) (a : ℝ) : Bound T e₁ c₁ (a • F) m := by
  simpa using! (const T a m).mul hf

theorem neg (hf : Bound T e₁ c₁ F m) : Bound T e₁ c₁ (-F) m := by
  simpa using hf.smul (-1)

theorem sub (hf : Bound T e₁ c₁ F m) (hh : Bound T e₁ c₁ H m) : Bound T e₁ c₁ (F-H) m := by
  rw [sub_eq_add_neg]
  exact hf.add hh.neg

theorem inv (hf : Bound T e₁ false F m) (hu : UnitAt W e₁ (T.get F)) :
    Bound T (-e₁) false F⁻¹ m := by
  induction m with
  | zero => exact ⟨hf.reg.inv hu.1,Grade.inv hu⟩
  | succ m ih =>
    refine grow (hf.reg.inv hu.1) (Grade.inv hu) fun v ↦ ?_
    have hh := ih hf.low
    apply (((hh.mul (hh.mul (hf.next v))).neg).cast (by omega)).congr
    filter_upwards [hf.reg,T.source,hu.1] with i hi hp hu'
    filter_upwards [hi.eventually_nhds,patch hp,hi.reg.continuousAt.eventually_ne
      (show F i (T.atPt i) ≠ 0 from hu')] with y hy hp' hy'
    exact (dir_inv hy hy' hp' v).symm

theorem fixed (T : Track d X W) (hf : Loc d f T.limit) (m : ℕ) :
    Bound T 0 false (fun _ ↦ f) m := by
  have hs : T.smooth (fun _ ↦ f) := T.tend.eventually hf.eventually_nhds
  have hp : Grade W 0 false (T.get (fun _ ↦ f)) :=
    Grade.plain (Poly.lim (hf.reg.continuousAt.tendsto.comp T.tend)) W
  induction m generalizing f with
  | zero => exact ⟨hs,hp⟩
  | succ m ih =>
    refine grow hs hp fun v ↦ ?_
    have hh := hf.dir (mem_chart_source (Vec d) T.limit.2) v
    exact ih hh (T.tend.eventually hh.eventually_nhds)
      (Grade.plain (Poly.lim (hh.reg.continuousAt.tendsto.comp T.tend)) W)
theorem exp (hf : Bound T 0 false F m) (hp : Poly R (fun i ↦ Real.exp (T.get F i))) :
    Bound T 0 false (fun i ↦ Real.exp ∘ F i) m := by
  have hs : T.smooth (fun i ↦ Real.exp ∘ F i) :=
    hf.reg.mono fun i hi ↦ hi.post Real.contDiff_exp
  induction m with
  | zero => exact ⟨hs,Grade.plain hp W⟩
  | succ m ih =>
    refine grow hs (Grade.plain hp W) fun v ↦ ?_
    apply ((ih hf.low).mul (hf.next v)).congr
    filter_upwards [hf.reg,T.source] with i hi hp'
    filter_upwards [hi.eventually_nhds,patch hp'] with y hy hy'
    exact (dir_exp hy hy' v).symm

theorem exp_sub_one (hf : Bound T 0 true F m) :
    Bound T 0 true ((fun i ↦ Real.exp ∘ F i) - (1 : Family ι X)) m := by
  have hs : T.smooth ((fun i ↦ Real.exp ∘ F i) - (1 : Family ι X)) :=
    hf.reg.mono fun i hi ↦ (hi.post Real.contDiff_exp).sub Local.one
  have hq := hf.value.rap
  have hg : Grade W 0 true (T.get ((fun i ↦ Real.exp ∘ F i) - (1 : Family ι X))) := by
    apply Grade.quick
    rw [normalized_zero]
    apply ((Poly.const R 2).mul_rapid hq).mono
    filter_upwards [hq 0] with i hi
    rw [zpow_zero] at hi
    change |Real.exp (T.get F i) - 1| ≤ |2 * T.get F i|
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact Real.abs_exp_sub_one_le hi
  cases m with
  | zero => exact ⟨hs,hg⟩
  | succ m =>
    refine grow hs hg fun v ↦ ?_
    have hp := Poly.lim (Real.continuous_exp.continuousAt.tendsto.comp hq.limit)
    apply ((hf.low.forget.exp hp).mul (hf.next v)).congr
    filter_upwards [hf.reg,T.source] with i hi hp'
    filter_upwards [hi.eventually_nhds,patch hp'] with y hy hy'
    have hy₀ : Loc d (F i) y := hy
    change Real.exp (F i y) * dir T.limit.2 v (F i) y =
      dir T.limit.2 v ((Real.exp ∘ F i) - 1) y
    rw [sub_eq_add_neg,show -(1 : ℝ × X → ℝ) = (fun _ ↦ -1) from rfl,
      dir_add (hy₀.post Real.contDiff_exp) (Local.const _) hy',dir_const,Pi.zero_apply,
      add_zero,dir_exp hy₀ hy']

end Bound

end Repair

end Lorentz

end RobustWave
