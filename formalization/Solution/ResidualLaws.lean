module

public import Solution.PhysicalBeam

/-! Linearity and locality of the physical scalar wave defect, including finite sums and variable constants on a track. -/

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


omit [T2Space X] [IsManifold (Iₑ d) ∞ X] in
theorem defect_germ (B : Body d X) (V : ℝ × X → ℝ) (he : f =ᶠ[𝓝 z] g) :
    Repair.defect B f V =ᶠ[𝓝 z] Repair.defect B g V :=
  (box_germ B he).sub ((EventuallyEq.refl _ V).mul he)

theorem Local.add_defect (hf : Loc d f z) (hg : Loc d g z) (B : Body d X)
    (V : ℝ × X → ℝ) : Repair.defect B (f+g) V z = Repair.defect B f V z + Repair.defect B g V z := by
  simp only [Repair.defect,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,hf.add_wave hg]; ring

theorem Local.scale_defect (hf : Loc d f z) (B : Body d X) (V : ℝ × X → ℝ) (s : ℝ) :
    Repair.defect B (s • f) V z = s * Repair.defect B f V z := by
  simp only [Repair.defect,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,hf.scale_wave]; ring

theorem Local.sub_defect (hf : Loc d f z) (hg : Loc d g z) (B : Body d X)
    (V : ℝ × X → ℝ) : Repair.defect B (f-g) V z = Repair.defect B f V z - Repair.defect B g V z := by
  have h := hf.add_defect (hg.smul (-1)) B V
  rw [hg.scale_defect,neg_one_smul,neg_one_mul,←sub_eq_add_neg,←sub_eq_add_neg] at h
  exact h

theorem defect_zero (B : Body d X) (V : ℝ × X → ℝ) : Repair.defect B 0 V = 0 := by
  funext x
  simpa only [zero_smul,zero_mul,Pi.zero_apply] using
    (Local.const (d:=d) (z:=x) (0:ℝ)).scale_defect B V 0

theorem defect_sum {I : Type*} {t : Finset I} {g : I → ℝ × X → ℝ}
    (hg : ∀ i ∈ t, Loc d (g i) z) (B : Body d X) (V : ℝ × X → ℝ) :
    Loc d (∑ i ∈ t, g i) z ∧ Repair.defect B (∑ i ∈ t, g i) V z = ∑ i ∈ t, Repair.defect B (g i) V z := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,defect_zero]; exact ⟨Local.const 0,rfl⟩
  | @insert a t ha ih =>
    have h := hg a (Finset.mem_insert_self ..)
    obtain ⟨hs,he⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha,Finset.sum_insert ha,h.add_defect hs,he]
    exact ⟨h.add hs,rfl⟩

theorem Jets.residual (hf : Jets T e₁ c₁ F) (hv : Jets T 0 false V₀)
    (hB : Admissible B) : Jets T e₁ c₁ (fun i ↦ Repair.defect B (F i) (V₀ i)) := by
  have hm := hv.mul hf
  rw [zero_add,Bool.false_or] at hm
  exact (hf.wave hB).sub hm

end Lorentz.Repair

end RobustWave
