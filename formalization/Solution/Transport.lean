module

public import Solution.Atlas
public import Solution.StrictAvoid

/-! Transformation laws for Γ and the covariant space-time Hessian on overlaps. -/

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

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 550000 in
theorem Admissible.form_change_deriv (hB : Admissible B) (h : y ∈ (changeChart x p).source)
    (u v w : Vec d) :
    let φ := changeChart (d := d) x p
    let L := fderiv ℝ φ y
    let N := fderiv ℝ (fderiv ℝ φ) y
    let G := gForm B p (φ y)
    fderiv ℝ (gForm B x) y u v w =
      fderiv ℝ (gForm B p) (φ y) (L u) (L v) (L w) +
        G (N u v) (L w) + G (L v) (N u w) := by
  let φ := changeChart (d := d) x p
  have hd : ContDiffAt ℝ 2 φ y := (changeChart_smooth h).of_le (by simp)
  have he : (fun z ↦ gForm B x z v w) =ᶠ[𝓝 y]
      (fun z ↦ gForm B p (φ z) (fderiv ℝ φ z v) (fderiv ℝ φ z w)) := by
    filter_upwards [φ.open_source.mem_nhds h] with z hz
    exact form_change B hz v w
  have ha := ((hB.form_smooth (p := x) h.1).differentiableAt (by simp)).hasFDerivAt
  have hl := ((ha.clm_apply (hasFDerivAt_const v y)).clm_apply (hasFDerivAt_const w y))
  have hb := ((hB.form_smooth (changeChart_target h)).differentiableAt (by simp)).hasFDerivAt
  have hc := hb.comp y (hd.differentiableAt (by norm_num)).hasFDerivAt
  have hr := (hc.clm_apply (c2_direction hd v)).clm_apply (c2_direction hd w)
  have hm := DFunLike.congr_fun (hl.unique (hr.congr_of_eventuallyEq he)) u
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,add_apply,zero_apply,
    map_zero,zero_add,Function.comp_apply] at hm
  dsimp only
  rw [hm]
  unfold φ
  ring

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 530000 in
theorem Admissible.gamma_change (hB : Admissible B) (h : y ∈ (changeChart x p).source)
    (u v : Vec d) :
    let φ := changeChart (d := d) x p
    let L := fderiv ℝ φ y
    L (gamma B x y u v) =
      fderiv ℝ (fderiv ℝ φ) y u v + gamma B p (φ y) (L u) (L v) := by
  let φ := changeChart (d := d) x p
  let L := fderiv ℝ φ y
  let N := fderiv ℝ (fderiv ℝ φ) y
  have hsym (u v : Vec d) : N u v = N v u :=
    ((changeChart_smooth h).isSymmSndFDerivAt (by simp)).eq u v
  apply gForm_ext B (changeChart_target h)
  intro a
  obtain ⟨w,rfl⟩ := (changeChart_bijective h).2 a
  have h1 := hB.koszul (p := x) h.1 u v w
  have h2 := hB.koszul (changeChart_target h) (L u) (L v) (L w)
  dsimp only at h1 h2
  rw [form_change B h,hB.form_change_deriv h,hB.form_change_deriv h,
    hB.form_change_deriv h,hsym v u,hsym w u,hsym w v,
    gForm_symm B p (φ y) (N u w) (L v)] at h1
  rw [map_add (gForm B p (φ y)),add_apply]
  unfold L φ at h2
  linarith only [h1,h2]

variable {f : ℝ × X → ℝ}

omit [IsManifold (Iₑ d) ∞ X] [MeasurableSpace X] in
theorem localField_change (h : y ∈ (changeChart x p).source) (t : ℝ) (f : ℝ × X → ℝ) :
    localField x f =ᶠ[𝓝 (t,y)] localField p f ∘ productMap 0 (changeChart x p) := by
  filter_upwards [continuous_snd.continuousAt.eventually (changeChart_inv h)] with z hz
  simp only [localField,productMap,Function.comp_apply,sub_zero,hz]

omit [MeasurableSpace X] in
theorem localField_change_regular (h : y ∈ (changeChart x p).source)
    (hf : ContDiffAt ℝ 2 (localField p f) (t,changeChart x p y)) :
    ContDiffAt ℝ 2 (localField x f) (t,y) := by
  have hd : ContDiffAt ℝ 2 (changeChart x p) (t,y).2 := (changeChart_smooth h).of_le (by simp)
  have hg := productMap_reg hd 0
  refine ContDiffAt.congr_of_eventuallyEq (ContDiffAt.comp (t,y) ?_ hg) (localField_change h t f)
  simpa [productMap] using hf

omit [MeasurableSpace X] in
theorem localField_change_deriv (h : y ∈ (changeChart x p).source)
    (hf : ContDiffAt ℝ 2 (localField p f) (t,changeChart x p y)) (v : ℝ × Vec d) :
    fderiv ℝ (localField x f) (t,y) v =
      fderiv ℝ (localField p f) (t,changeChart x p y)
        (v.1,fderiv ℝ (changeChart x p) y v.2) := by
  let g := productMap 0 (changeChart (d := d) x p)
  have hd : ContDiffAt ℝ 2 (changeChart x p) (t,y).2 := (changeChart_smooth h).of_le (by simp)
  have hg := productMap_reg hd 0
  have he : g (t,y) = (t,changeChart x p y) := by simp [g,productMap]
  have hf' : ContDiffAt ℝ 2 (localField p f) (g (t,y)) := he.symm ▸ hf
  rw [(localField_change h t f).fderiv_eq, fderiv_comp _ (hf'.differentiableAt (by norm_num))
    (hg.differentiableAt (by norm_num)),ContinuousLinearMap.comp_apply,
    productMap_deriv (hd.differentiableAt (by norm_num)),he]

theorem Admissible.hess_change (hB : Admissible B) (h : y ∈ (changeChart x p).source)
    (hf : ContDiffAt ℝ 2 (localField p f) (t,changeChart x p y)) (u v : ℝ × Vec d) :
    let L := fderiv ℝ (changeChart x p) y
    hess B x (localField x f) (t,y) u v =
      hess B p (localField p f) (t,changeChart x p y) (u.1,L u.2) (v.1,L v.2) := by
  let g := productMap 0 (changeChart (d := d) x p)
  have hd : ContDiffAt ℝ 2 (changeChart x p) (t,y).2 := (changeChart_smooth h).of_le (by simp)
  have hg := productMap_reg hd 0
  have he : g (t,y) = (t,changeChart x p y) := by simp [g,productMap]
  have hf' : ContDiffAt ℝ 2 (localField p f) (g (t,y)) := he.symm ▸ hf
  dsimp only
  rw [hess_congr (localField_change h t f),hess,c2_chain hf' hg,
    fderiv_comp _ (hf'.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num)),
    ContinuousLinearMap.comp_apply]
  simp only [g,productMap_second hd,productMap_deriv (hd.differentiableAt (by norm_num))]
  unfold g at he
  rw [he,hB.gamma_change h]
  dsimp only [hess]
  rw [show ∀ a b : Vec d, ((0:ℝ),a+b) = (0,a) + (0,b) from fun a b ↦
    Prod.ext (zero_add _).symm rfl,map_add]
  abel

end RobustWave
