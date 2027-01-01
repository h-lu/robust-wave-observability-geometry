module

public import Solution.BoundRules

/-! Filter form of the simultaneous estimates for each fixed order. Coefficients of the metric in a fixed patch are included by the fixed-field rule. -/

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

section
omit [IsManifold (Iₑ d) ∞ X]

theorem Jets.reg (hf : Jets T e₁ c₁ F) : T.smooth F := (hf 0).reg
theorem Jets.value (hf : Jets T e₁ c₁ F) : Grade W e₁ c₁ (T.get F) := (hf 0).value
theorem Jets.forget (hf : Jets T e₁ c₁ F) : Jets T e₁ false F := fun m ↦ (hf m).forget
theorem Jets.cast (hf : Jets T e₁ c₁ F) (he : e₁ = e₂) : Jets T e₂ c₁ F := he ▸ hf
theorem Jets.const (T : Track d X W) (a : ℝ) : Jets T 0 false (fun _ _ ↦ a) :=
  fun m ↦ Bound.const T a m
theorem Jets.one (T : Track d X W) : Jets T 0 false 1 := Jets.const T 1
theorem Jets.zero (T : Track d X W) (e : ℤ) (c : Bool) : Jets T e c 0 :=
  fun m ↦ Bound.zero T e c m

theorem UnitAt.mul {f g : ι → ℝ} (hf : UnitAt W e₁ f) (hg : UnitAt W e₂ g) :
    UnitAt W (e₁+e₂) (f*g) := by
  refine ⟨?_,(hf.2.mul hg.2).congr ?_⟩
  · filter_upwards [hf.1,hg.1] with i hi hi'
    exact mul_ne_zero hi hi'
  · filter_upwards [normalized_mul W f g e₁ e₂] with i hi
    simp only [Pi.inv_apply,Pi.mul_apply,hi,mul_inv]

theorem UnitAt.pow {f : ι → ℝ} (hf : UnitAt W e₁ f) (m : ℕ) :
    UnitAt W ((m:ℤ)*e₁) (f^m) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,pow_zero]
    exact UnitAt.zero W one_ne_zero tendsto_const_nhds
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact ih.mul hf

omit [ChartedSpace (Vec d) X] in
theorem Track.weigh (T : Track d X W) (he : T.get H =ᶠ[R.l] W.val) :
    UnitAt W 1 (T.get H) := by
  refine ⟨?_,(Poly.const R 1).congr ?_⟩
  · filter_upwards [W.pos,he] with i hi hei
    exact hei ▸ hi.ne'
  · filter_upwards [W.pos,he] with i hi hei
    simp [normalized, hei,hi.ne']
end

namespace Jets
theorem congr (hf : Jets T e₁ c₁ F) (hh : T.agrees F H) : Jets T e₁ c₁ H :=
  fun m ↦ (hf m).congr hh

theorem fixed (T : Track d X W) (hf : Loc d f T.limit) :
    Jets T 0 false (fun _ ↦ f) := Bound.fixed T hf

theorem next (hf : Jets T e₁ c₁ F) (v : ℝ × Vec d) : Jets T e₁ c₁ (T.next v F) :=
  fun m ↦ (hf (m+1)).next v

theorem smul (hf : Jets T e₁ c₁ F) (a : ℝ) : Jets T e₁ c₁ (a • F) :=
  fun m ↦ (hf m).smul a

theorem add (hf : Jets T e₁ c₁ F) (hh : Jets T e₁ c₁ H) : Jets T e₁ c₁ (F+H) :=
  fun m ↦ (hf m).add (hh m)

theorem sub (hf : Jets T e₁ c₁ F) (hh : Jets T e₁ c₁ H) : Jets T e₁ c₁ (F-H) :=
  fun m ↦ (hf m).sub (hh m)

theorem neg (hf : Jets T e₁ c₁ F) : Jets T e₁ c₁ (-F) :=
  fun m ↦ (hf m).neg

theorem mul (hf : Jets T e₁ c₁ F) (hh : Jets T e₂ c₂ H) :
    Jets T (e₁+e₂) (c₁ || c₂) (F*H) := fun m ↦ (hf m).mul (hh m)

theorem inv (hf : Jets T e₁ false F) (hu : UnitAt W e₁ (T.get F)) :
    Jets T (-e₁) false F⁻¹ := fun m ↦ (hf m).inv hu

theorem div (hf : Jets T e₁ c₁ F) (hh : Jets T e₂ false H) (hu : UnitAt W e₂ (T.get H)) :
    Jets T (e₁-e₂) c₁ (F/H) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  simpa using hf.mul (hh.inv hu)

theorem pow (hf : Jets T e₁ false F) (m : ℕ) : Jets T ((m:ℤ)*e₁) false (F^m) := by
  induction m with
  | zero => simpa using one T
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact ih.mul hf

theorem sum {α : Type*} {u : α → Family ι X} {s : Finset α}
    (h : ∀ a ∈ s, Jets T e₁ c₁ (u a)) : Jets T e₁ c₁ (∑ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero T e₁ c₁
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih (fun x hx ↦ h x (by simp [hx])))

theorem exp_sub_one (hf : Jets T 0 true F) :
    Jets T 0 true ((fun i ↦ Real.exp ∘ F i) - (1 : Family ι X)) :=
  fun m ↦ (hf m).exp_sub_one
end Jets

end Repair

end Lorentz

end RobustWave
