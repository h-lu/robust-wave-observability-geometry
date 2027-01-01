module

public import Solution.RepairBounds

/-! A weighted estimate for each matrix entry, invertibility, and the two coefficients of the final gauge. No uniform nonvanishing of the trial field is used. -/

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

omit [MeasurableSpace X] [T2Space X] in
theorem Jets.restore (hf : Jets T e₁ true (F-H)) (hh : Jets T e₁ false H) :
    Jets T e₁ false F := by
  simpa using hf.forget.add hh

omit [MeasurableSpace X] [T2Space X] [IsManifold (Iₑ d) ∞ X] in
theorem Jets.near_one (hf : Jets T 0 true (F-1)) : UnitAt W 0 (T.get F) := by
  apply UnitAt.zero W one_ne_zero
  have hh : Tendsto (T.get F - 1) R.l (𝓝 0) := hf.value.rap.limit
  simpa using hh.add (tendsto_const_nhds (x := (1:ℝ)))

structure Entries (B : Body d X) (T : Track d X W) (F A₀ C : Family ι X) : Prop where
  left : Jets T 0 true ((fun i ↦ m11 B (F i) (A₀ i)) - 1)
  top : Jets T (-1) true (fun i ↦ m12 B (F i) (C i))
  bottom : Jets T 1 true (fun i ↦ m21 B (F i) (A₀ i) (C i))
  right : Jets T 0 true ((fun i ↦ m22 B (F i) (A₀ i) (C i)) - 1)

theorem Jets.entries (hf : Jets T 1 false F) (ha : Jets T (-2) true A₀)
    (hc : Jets T (-3) true C) (hB : Admissible B) : Entries B T F A₀ C := by
  have hw := (hf.adjust ha hc hB).restore hf
  have hq := hf.quad hB
  refine ⟨?_,hc.mul hq,(hf.linOne ha hw hB).add (hf.linOne ha hf hB),?_⟩
  · apply (ha.mul hq).congr
    exact Eventually.of_forall fun i ↦ Eventually.of_forall fun y ↦ by simp [m11]
  · apply ((hf.linTwo ha hc hw hB).add (hf.linTwo ha hc hf hB)).congr
    exact Eventually.of_forall fun i ↦ Eventually.of_forall fun y ↦ by simp [m22]

omit [T2Space X] in
theorem Entries.difference (h : Entries B T F A₀ C) :
    Jets T 0 true ((fun i ↦ det B (F i) (A₀ i) (C i)) - 1) := by
  have hh := ((h.left.mul (h.right.restore (Jets.one T))).add h.right).sub (h.top.mul h.bottom)
  apply hh.congr
  exact Eventually.of_forall fun i ↦ Eventually.of_forall fun y ↦ by
    simp only [det,Pi.sub_apply,Pi.add_apply,Pi.one_apply,Pi.mul_apply]
    ring

theorem Data.invert (hD : Data B T F H V₀) :
    UnitAt W 0 (T.get fun i ↦ jac B (F i) (H i) (V₀ i)) :=
  (hD.field.entries hD.coefs.1 hD.coefs.2 hD.good).difference.near_one

theorem Data.inverseBounds (hD : Data B T F H V₀) :
    Jets T 0 true (fun i ↦ correction₁ B (F i) (H i) (V₀ i)) ∧
    Jets T (-1) true (fun i ↦ correction₂ B (F i) (H i) (V₀ i)) := by
  have ⟨ha,hc⟩ := hD.coefs
  have ⟨hl,hr⟩ := hD.idealBounds ha hc
  have hm := hD.field.entries ha hc hD.good
  have hi := hm.difference.restore (Jets.one T)
  have hα := (hr.mul hm.bottom).sub (hl.mul (hm.right.restore (Jets.one T)))
  have hβ := (hl.mul hm.top).sub (hr.mul (hm.left.restore (Jets.one T)))
  exact ⟨hα.div hi hD.invert, (hβ.div hi hD.invert).smul (1/2)⟩

theorem Data.pre (hD : Data B T F H V₀) :
    Jets T 1 true ((fun i ↦ prefield B (F i) (H i) (V₀ i)) - F) :=
  hD.field.adjust hD.coefs.1 hD.coefs.2 hD.good

theorem Data.shift (hD : Data B T F H V₀) :
    Jets T 0 true (fun i ↦ Repair.shift B (F i) (H i) (V₀ i)) := by
  have hw := hD.pre.restore hD.field
  have ⟨hα,hβ⟩ := hD.inverseBounds
  have hφ := hβ.mul hw
  exact ((hα.neg.add ((hw.form hβ hD.good).smul 2)).add (hφ.wave hD.good)).add (hφ.quad hD.good)

theorem Data.change (hD : Data B T F H V₀) :
    Jets T 1 true ((fun i ↦ Repair.field B (F i) (H i) (V₀ i)) - F) := by
  have hw := hD.pre.restore hD.field
  have hφ := hD.inverseBounds.2.mul hw
  apply ((hφ.exp_sub_one.mul hw).add hD.pre).congr
  exact Eventually.of_forall fun i ↦ Eventually.of_forall fun y ↦ by
    simp only [Repair.field,lift,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.one_apply]
    ring

theorem Data.equation (hD : Data B T F H V₀) :
    ∀ᶠ i in R.l, let z := T.atPt i
                 let u := Repair.field B (F i) (H i) (V₀ i)
                 let V := V₀ i + Repair.shift B (F i) (H i) (V₀ i)
                 Loc d u z ∧ Loc d V z ∧ box B u z = V z * u z := by
  filter_upwards [hD.field.reg,hD.weight.reg,hD.background.reg,(T.weigh hD.evaluates).1,
    hD.nonsingular.1,hD.invert.1] with i hf hh hv hp hs hi
  obtain ⟨hu,hv',he⟩ := exact_local hD.good hf hh hv hp hs hi
  exact ⟨hu,hv.add hv',he⟩

end Repair

end Lorentz

end RobustWave
