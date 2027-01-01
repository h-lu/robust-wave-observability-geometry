module

public import Solution.PullHess
public import Solution.Witness
public import Solution.Exterior

/-! The exposed-plane test in §2, pulled back through the prescribed isometry. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ} {q a : Vec d} {ε : ℝ}

def exposedTest (q a : Vec d) (ε : ℝ) (z : ℝ × Vec d) :=
  ⟪a,z.2-q⟫ + quadWeight q ε (ε/2) 0 z

theorem exposedTest_smooth (q a : Vec d) (ε : ℝ) :
    ContDiff ℝ ∞ (exposedTest q a ε) :=
  (contDiff_const.inner ℝ (contDiff_snd.sub contDiff_const)).add (quadWeight_smooth _ _ _ _)

theorem exposedTest_deriv (q a : Vec d) (ε : ℝ) (z w : ℝ × Vec d) :
    fderiv ℝ (exposedTest q a ε) z w =
      ⟪a,w.2⟫ + fderiv ℝ (quadWeight q ε (ε/2) 0) z w := by
  have h1 := (hasFDerivAt_const (𝕜 := ℝ) a z).inner ℝ (hasFDerivAt_snd.sub_const q)
  have h2 := ((quadWeight_smooth q ε (ε/2) 0).differentiable (by simp) z).hasFDerivAt
  unfold exposedTest
  rw [(h1.fun_add h2).fderiv]
  simp [fderivInnerCLM_apply]

theorem exposedTest_light (q a : Vec d) (he : 0 < ε) (z : ℝ × Vec d) :
    Light (exposedTest q a ε) z := by
  intro v hv
  simp only [exposedTest_deriv]
  rw [fderiv_const_add]
  exact quadWeight_light q 0 (show ε / 2 < ε by linarith) z v hv

theorem exposedTest_noncritical {z : ℝ × Vec d} (ha : ‖a‖ = 1)
    (he : 0 < 1 + 2 * ε * ⟪z.2-q,a⟫) :
    fderiv ℝ (exposedTest q a ε) z ≠ 0 := by
  intro h
  have hp := DFunLike.congr_fun h (0,a)
  simp only [exposedTest_deriv,quadWeight_deriv,real_inner_self_eq_norm_sq,ha,zero_apply] at hp
  linarith
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {H E F W G : Set (ℝ × X)}
    {p : X} {b t : ℝ} {ρ : Vec d → ℝ}

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable [IsManifold (Iₑ d) ∞ X] {Φ : X → Vec d} {y : Vec d}

/-- A regular, strictly light-convex flat test excludes a relative maximum
on the witness wherever the sign constraint has been removed. -/
theorem Witness.exclude_flat_test (hw : Witness B b H E F)
    (hB : Admissible B) (hΦ : Realizes B Φ) (hz : (t,p) ∈ F) (hx : p ∈ B.D)
    (ht : t ∈ Ioo (-b) b) (hne : (t,p) ∉ E)
    {f : ℝ × Vec d → ℝ} {c : ℝ}
    (hf : ContDiffAt ℝ 2 f (t-c,Φ p)) (hl : Light f (t-c,Φ p))
    (hd : fderiv ℝ f (t-c,Φ p) ≠ 0)
    (hm : IsLocalMaxOn (f ∘ productMap c Φ) F (t,p)) : False := by
  let y := chartAt (Vec d) p p
  let z := (t,y)
  let φ := chartMap p Φ
  let g := productMap c φ
  have hy : y ∈ (chartAt (Vec d) p).target := mem_chart_target _ _
  have hx' : (chartAt (Vec d) p).symm y ∈ B.D := by
    rw [(chartAt (Vec d) p).left_inv (mem_chart_source _ _)]
    exact hx
  have hφ : ContDiffAt ℝ 2 φ z.2 := (hΦ.regular hy).of_le (by simp)
  have hg : ContDiffAt ℝ 2 g z := productMap_reg hφ c
  have hv : g z = (t-c,Φ p) := by
    simp [g,z,y,productMap,φ,chartMap]
  rw [← hv] at hd hl hf
  have hne' : fderiv ℝ (f ∘ g) z ≠ 0 := by
    rw [fderiv_comp z (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))]
    intro h
    apply hd
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨v,hv⟩ := (hΦ.bijective hy hx').2 w.2
    have hk := DFunLike.congr_fun h (w.1,v)
    rw [ContinuousLinearMap.comp_apply,productMap_deriv (hφ.differentiableAt (by norm_num)) c,
      hv] at hk
    exact hk
  obtain ⟨v,hs,_,hn⟩ := hw.test _ hz ht (f ∘ productMap c Φ) (hf.comp z hg) hm hne'
    (fun h ↦ False.elim (hne h))
  have hs' : ‖fderiv ℝ φ y v‖ ^ 2 = 1 := (hΦ.speed hy hx' v).symm.trans hs
  have hs'' : ‖fderiv ℝ φ y v‖ = 1 := by nlinarith [norm_nonneg (fderiv ℝ φ y v)]
  change hess B p (localField p (f ∘ productMap c Φ)) (t,y) (1,v) (1,v) ≤ 0 at hn
  have he := hΦ.pull_hess (t := t) (f := f) hB hy hx' c hf (1,v) (1,v)
  exact (hl _ hs'').not_ge (he ▸ hn)

end RobustWave
