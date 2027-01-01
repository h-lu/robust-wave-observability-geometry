module

public import Solution.GermDirection

/-! Finite and all-order jet bounds at varying points in a fixed chart. The weight is evaluated only at the point. The operators take derivatives of the original fields. -/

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
variable [instMan : IsManifold (Iₑ d) ∞ X]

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
abbrev Family (ι : Type*) (X : Type*) := ι → ℝ × X → ℝ
variable {F H U₀ A₀ V₀ C D : Family ι X}

structure Track (d : ℕ) (X : Type*) [TopologicalSpace X] (W : Weight R) where
  atPt : ι → ℝ × X
  limit : ℝ × X
  tend : Tendsto atPt R.l (𝓝 limit)

variable {T : Track d X W}

omit [MeasurableSpace X] [T2Space X] instMan

namespace Track
def get (T : Track d X W) (F : Family ι X) : ι → ℝ := fun i ↦ F i (T.atPt i)

def next (T : Track d X W) (v : ℝ × Vec d) (F : Family ι X) : Family ι X :=
  fun i ↦ dir T.limit.2 v (F i)

def agrees (T : Track d X W) (F H : Family ι X) :=
  ∀ᶠ i in R.l, F i =ᶠ[𝓝 (T.atPt i)] H i

def smooth (T : Track d X W) (F : Family ι X) :=
  ∀ᶠ i in R.l, Local (d := d) (F i) (T.atPt i)

theorem source (T : Track d X W) :
    ∀ᶠ i in R.l, (T.atPt i).2 ∈ (chartAt (Vec d) T.limit.2).source :=
  T.tend.eventually (patch (mem_chart_source (Vec d) T.limit.2))

omit [ChartedSpace (Vec d) X] in
theorem agrees.get (hh : T.agrees F H) : T.get F =ᶠ[R.l] T.get H :=
  hh.mono fun _ h ↦ h.eq_of_nhds

theorem smooth.congr (hf : T.smooth F) (hh : T.agrees F H) : T.smooth H := by
  filter_upwards [hf,hh] with i hi hi'
  exact hi.congr hi'

theorem smooth.add (hf : T.smooth F) (hh : T.smooth H) : T.smooth (F+H) := by
  filter_upwards [hf,hh] with i hi hi'
  exact hi.add hi'

theorem smooth.mul (hf : T.smooth F) (hh : T.smooth H) : T.smooth (F*H) := by
  filter_upwards [hf,hh] with i hi hi'
  exact hi.mul hi'

theorem smooth.inv (hf : T.smooth F) (hu : ∀ᶠ i in R.l, T.get F i ≠ 0) :
    T.smooth F⁻¹ := by
  filter_upwards [hf,hu] with i hi hi'
  exact hi.inv hi'
end Track

def Through (T : Track d X W) (e : ℤ) (c : Bool) (F : Family ι X) (m : ℕ) : Prop :=
  Nat.rec (motive := fun _ ↦ Family ι X → Prop)
    (fun H ↦ Grade W e c (T.get H))
    (fun _ prev H ↦ Grade W e c (T.get H) ∧ ∀ v : ℝ × Vec d, prev (T.next v H)) m F

structure Bound (T : Track d X W) (e : ℤ) (c : Bool) (F : Family ι X) (m : ℕ) : Prop where
  reg : T.smooth F
  jet : Through T e c F m

def Jets (T : Track d X W) (e : ℤ) (c : Bool) (F : Family ι X) :=
  ∀ m : ℕ, Bound T e c F m

namespace Through
theorem value (hf : Through T e₁ c₁ F m) : Grade W e₁ c₁ (T.get F) := by
  cases m with
  | zero => exact hf
  | succ => exact hf.1

theorem low (hf : Through T e₁ c₁ F (m+1)) : Through T e₁ c₁ F m := by
  induction m generalizing F with
  | zero => exact hf.1
  | succ _ ih => exact ⟨hf.1, fun v ↦ ih (hf.2 v)⟩

theorem forget (hf : Through T e₁ c₁ F m) : Through T e₁ false F m := by
  induction m generalizing F with
  | zero => exact hf.value.forget
  | succ _ ih => exact ⟨hf.1.forget, fun v ↦ ih (hf.2 v)⟩

include instMan in
theorem congr (hf : Through T e₁ c₁ F m) (hh : T.agrees F H) : Through T e₁ c₁ H m := by
  induction m generalizing F H with
  | zero => exact hf.value.congr hh.get
  | succ _ ih =>
    refine ⟨hf.1.congr hh.get, fun v ↦ ih (hf.2 v) ?_⟩
    filter_upwards [hh,T.source] with i hi hi'
    exact dir_congr hi hi' v
end Through

namespace Bound
theorem value (hf : Bound T e₁ c₁ F m) : Grade W e₁ c₁ (T.get F) := hf.jet.value

theorem low (hf : Bound T e₁ c₁ F (m+1)) : Bound T e₁ c₁ F m := ⟨hf.reg,hf.jet.low⟩

theorem forget (hf : Bound T e₁ c₁ F m) : Bound T e₁ false F m := ⟨hf.reg,hf.jet.forget⟩

theorem cast (hf : Bound T e₁ c₁ F m) (he : e₁ = e₂) : Bound T e₂ c₁ F m := he ▸ hf

include instMan

theorem congr (hf : Bound T e₁ c₁ F m) (hh : T.agrees F H) : Bound T e₁ c₁ H m :=
  ⟨hf.reg.congr hh,hf.jet.congr hh⟩

theorem next (hf : Bound T e₁ c₁ F (m+1)) (v : ℝ × Vec d) :
    Bound T e₁ c₁ (T.next v F) m := by
  refine ⟨?_,hf.jet.2 v⟩
  filter_upwards [hf.reg,T.source] with i hi hi'
  exact hi.dir hi' v
end Bound

end Repair

end Lorentz

end RobustWave
