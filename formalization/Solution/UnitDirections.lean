module

public import Solution.Continuity

/-! Uniform neighborhood statements for all spatial g-unit directions, using a fixed compact sphere. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {H E F W G : Set (ℝ × X)}
    {p : X} {b t : ℝ} {ρ : Vec d → ℝ}

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {x : X} {y : Vec d}

variable [IsManifold (Iₑ d) ∞ X]

def toUnit (B : Body d X) (p : X) (y v : Vec d) : Vec d :=
  (Real.sqrt (gForm B p y v v))⁻¹ • v

theorem toUnit_unit (B : Body d X) (hy : y ∈ (chartAt (Vec d) p).target)
    {v : Vec d} (hv : v ≠ 0) :
    gForm B p y (toUnit B p y v) (toUnit B p y v) = 1 := by
  have hp := gForm_pos B hy hv
  rw [toUnit,map_smul (gForm B p y),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,
    ← sq,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

omit [IsManifold (Iₑ d) ∞ X] in
theorem toUnit_surj {v : Vec d} (hv : gForm B p y v v = 1) :
    ∃ w ∈ Metric.sphere (0:Vec d) 1, toUnit B p y w = v := by
  have hn : v ≠ 0 := by
    intro h
    simp [h] at hv
  have hp := norm_pos_iff.mpr hn
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · simp [norm_smul,hp.ne']
  · rw [toUnit,map_smul (gForm B p y),smul_apply,map_smul,smul_eq_mul,smul_eq_mul,hv,mul_one,
      ← sq,Real.sqrt_sq (inv_nonneg.mpr hp.le),inv_inv,smul_inv_smul₀ hp.ne']

theorem Admissible.toUnit_cont (hB : Admissible B)
    {A : Type*} [TopologicalSpace A] {a : A} {r u : A → Vec d}
    (hr : ContinuousAt r a) (hy : r a ∈ (chartAt (Vec d) p).target)
    (hu : ContinuousAt u a) (hne : u a ≠ 0) :
    ContinuousAt (fun s ↦ toUnit B p (r s) (u s)) a :=
  (((hB.form_cont hr hy hu hu).sqrt).inv₀
    (Real.sqrt_pos.mpr (gForm_pos B hy hne)).ne').smul hu

theorem Admissible.eventually_unit (hB : Admissible B)
    {A : Type*} [TopologicalSpace A] {a : A} {r : A → Vec d}
    (hr : ContinuousAt r a) (hy : r a ∈ (chartAt (Vec d) p).target)
    {P : A → Vec d → Prop}
    (h : ∀ v, gForm B p (r a) v v = 1 →
      ∀ᶠ z : A × Vec d in 𝓝 (a,v), P z.1 z.2) :
    ∀ᶠ x in 𝓝 a, ∀ v, gForm B p (r x) v v = 1 → P x v := by
  have hh : ∀ᶠ x in 𝓝 a, ∀ w ∈ Metric.sphere (0:Vec d) 1,
      P x (toUnit B p (r x) w) := by
    apply (isCompact_sphere (0:Vec d) 1).eventually_forall_of_forall_eventually
    intro w hw
    have hn : w ≠ 0 := by
      rintro rfl
      simp at hw
    have hc : ContinuousAt (fun z : A × Vec d ↦ (z.1,toUnit B p (r z.1) z.2)) (a,w) :=
      continuousAt_fst.prodMk_nhds
        (hB.toUnit_cont (hr.comp continuousAt_fst) hy continuousAt_snd hn)
    exact hc.eventually (h _ (toUnit_unit B hy hn))
  filter_upwards [hh] with x hx
  intro v hv
  obtain ⟨w,hw,rfl⟩ := toUnit_surj hv
  exact hx _ hw

end RobustWave
