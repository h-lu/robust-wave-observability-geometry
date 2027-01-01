module

public import Solution.GradientHess

/-! Uniform bound for the Rellich bulk term by compactness of the bundle of metric unit spheres. -/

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

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {a g r : X → ℝ} {ρ : Vec d → ℝ}


omit [IsManifold (Iₑ d) ∞ X] in
theorem spaceHess_scale (B : Body d X) (p : X) (y : Vec d) (f : Vec d → ℝ) (v : Vec d) (r : ℝ) :
    spaceHess B p y f (r • v) (r • v) = r^2 * spaceHess B p y f v v := by
  rw [spaceHess_axes B p y f (r • v),spaceHess_axes B p y f v]
  simp only [Finset.mul_sum,PiLp.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem Admissible.sHess_cont (hB : Admissible B) {A : Type*} [TopologicalSpace A]
    {z : A} {r v : A → Vec d} {f : Vec d → ℝ}
    (hr : ContinuousAt r z) (hy : r z ∈ (chartAt (Vec d) p).target)
    (hv : ContinuousAt v z) (hf : ContDiffAt ℝ ∞ f (r z)) :
    ContinuousAt (fun w ↦ spaceHess B p (r w) f (v w) (v w)) z := by
  have hc := hf.fderiv_right (m := ∞) (by simp)
  exact ((((hc.fderiv_right (m := ∞) (by simp)).continuousAt.comp hr).clm_apply hv).clm_apply hv).sub
    ((hc.continuousAt.comp hr).clm_apply (hB.gamma_cont hr hy hv hv))

theorem Admissible.rellich_local (hB : Admissible B) (ha : ContMDiff (Iₑ d) Iᵣ ∞ a) (p : X) :
    ∀ᶠ z : ℝ × X in 𝓝 (0,p), ∀ g : X → ℝ, ContMDiff (Iₑ d) Iᵣ ∞ g →
      z.1 * |rellichTerm B a g z.2| ≤ gradDot B g g z.2 := by
  let c := chartAt (Vec d) p
  let H (x : X) (v : Vec d) := spaceHess B p (c x) (a ∘ c.symm) v v
  have hc : ContinuousAt (fun z : ℝ × X ↦ c z.2) (0,p) :=
    (c.continuousAt (mem_chart_source _ p)).comp continuousAt_snd
  have hh : ∀ᶠ z : ℝ × X in 𝓝 (0,p), ∀ v, gForm B p (c z.2) v v = 1 →
      z.1 * |2 * H z.2 v - lap B a z.2| < 1 := by
    apply hB.eventually_unit hc (mem_chart_target _ p)
    intro v _
    have hd : ContinuousAt (fun w : (ℝ × X) × Vec d ↦ H w.1.2 w.2) ((0,p),v) :=
      hB.sHess_cont (r := fun w : (ℝ × X) × Vec d ↦ c w.1.2)
        ((c.continuousAt (mem_chart_source _ p)).comp continuousAt_fst.snd) (mem_chart_target _ p)
        continuousAt_snd (field_reg_at (mem_chart_source _ p) (ha p))
    have he : ContinuousAt (fun w : (ℝ × X) × Vec d ↦
        w.1.1 * |2 * H w.1.2 w.2 - lap B a w.1.2|) ((0,p),v) :=
      continuousAt_fst.fst.mul ((continuousAt_const.mul hd).sub
        ((hB.lap_smooth ha).continuous.continuousAt.comp continuousAt_fst.snd)).abs
    exact he.eventually (gt_mem_nhds (by simp))
  filter_upwards [hh,continuousAt_snd.eventually (c.open_source.mem_nhds
    (mem_chart_source _ p))] with z hz hx
  intro g hg
  let v := chartGrad B p (g ∘ c.symm) (c z.2)
  have hy := c.map_source hx
  have he : gradDot B g g z.2 = gForm B p (c z.2) v v :=
    (gradDot_chart B hx (hg _) (hg _)).trans (sharp_apply B hy _ _).symm
  rw [hB.rellich_chart hx ha hg,he]
  change z.1 * |2 * H z.2 v - gForm B p (c z.2) v v * lap B a z.2| ≤ gForm B p (c z.2) v v
  by_cases hv : v = 0
  · rw [hv]
    simp [H,spaceHess,gamma]
  have hpos := gForm_pos B hy hv
  have hh' := hz _ (toUnit_unit B hy hv)
  unfold toUnit H at hh'
  rw [spaceHess_scale,inv_pow,Real.sq_sqrt hpos.le,
    show 2*((gForm B p (c z.2) v v)⁻¹ * H z.2 v) - lap B a z.2 =
        (2*H z.2 v - gForm B p (c z.2) v v * lap B a z.2) / gForm B p (c z.2) v v by
      field_simp,abs_div,abs_of_pos hpos,← mul_div_assoc,div_lt_iff₀ hpos,one_mul] at hh'
  exact hh'.le

theorem Admissible.rellich_bound (hB : Admissible B) (ha : ContMDiff (Iₑ d) Iᵣ ∞ a) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ B.D, ∀ g : X → ℝ, ContMDiff (Iₑ d) Iᵣ ∞ g →
      |rellichTerm B a g x| ≤ K * gradDot B g g x := by
  have h : ∀ᶠ r : ℝ in 𝓝 0, ∀ x ∈ B.D, ∀ g, ContMDiff (Iₑ d) Iᵣ ∞ g →
      r * |rellichTerm B a g x| ≤ gradDot B g g x :=
    hB.2.1.eventually_forall_of_forall_eventually fun x _ ↦ hB.rellich_local ha x
  have hh : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hg⟩ := (hh.and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨r⁻¹,inv_pos.mpr hr,fun x hx g h' ↦ (le_inv_mul_iff₀ hr).mpr (hg x hx g h')⟩

end RobustWave
