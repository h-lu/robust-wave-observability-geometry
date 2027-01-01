module

public import Solution.ExpTest
public import Solution.Patch

/-! A failed tangent test yields a smooth local function strictly negative on the other contact points. -/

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
variable {z : ℝ × X} {f g : ℝ × X → ℝ}

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]

theorem PairData.violation (D : PairData B b H E) (ht : z.1 ∈ Ioo (-b) b)
    (hf : ContDiffAt ℝ 2 (localField z.2 f) (coord (d := d) z.2 z))
    (hm : IsLocalMaxOn f F z) (ho : z ∈ E → Inward B f z) (hn : ¬ TangentTest B f z) :
    ∃ S : ℝ × X → ℝ, S z = 0 ∧
      (fderiv ℝ (localField z.2 f) (coord (d := d) z.2 z) ≠ 0 →
        fderiv ℝ (localField z.2 S) (coord (d := d) z.2 z) ≠ 0) ∧ ∀ᶠ x in 𝓝 z,
      ContMDiffAt (Iₛ d) 𝓘(ℝ, ℝ) ∞ S x ∧ x.1 ∈ Ioo (-b) b ∧
      Lit B S x ∧ (x ∈ E → Inward B S x) ∧ (x ∈ F → x ≠ z → S x < 0) := by
  let p := z.2
  let c := coord (d := d) p
  let a := c z
  let u := localField (d := d) p f
  have hs : z.2 ∈ (chartAt (Vec d) p).source := mem_chart_source _ _
  have hd : a.2 ∈ (chartAt (Vec d) p).target := mem_chart_target _ _
  have htan (v : Vec d) (hv : gForm B p a.2 v v = 1)
      (h : fderiv ℝ u a (1,v) = 0) : 0 < hess B p u a (1,v) (1,v) := by
    by_contra! hx
    exact hn ⟨v,(gForm_apply _ _ _ _ _).symm.trans hv,h,hx⟩
  obtain ⟨δ,hδ,hgain⟩ := D.body.tangent_gain hd hf htan
  let Q := expTest δ⁻¹ ∘ strictModel u a δ
  let S := Q ∘ c
  have hQ : ContDiff ℝ ∞ Q := (expTest_smooth _).comp (strictModel_smooth _ _ _)
  have he : localField p S =ᶠ[𝓝 a] Q := coord_germ hd Q
  have hS : ContDiffAt ℝ 2 (localField p S) a :=
    (hQ.contDiffAt.of_le (by simp)).congr_of_eventuallyEq he
  have hL : Lit B S z :=
    fun v hv ↦ (hgain v hv).trans_eq (hess_congr he _ _ _ _).symm
  have hN : z ∈ E → Inward B S z := by
    intro hze ρ hρ
    let n := ((0:ℝ),sharp B p a.2 (fderiv ℝ ρ a.2))
    change fderiv ℝ (localField p S) a n < 0
    rw [he.fderiv_eq]
    unfold Q
    rw [post_deriv ((expTest_smooth _).contDiffAt.of_le (by simp))
      ((strictModel_smooth _ _ _).contDiffAt.of_le (by simp)),strictModel_center,
      expTest_deriv,mul_zero,Real.exp_zero,one_mul,strictModel_deriv hf]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hδ) (ho hze ρ hρ)
  have hnear : ∀ᶠ x in 𝓝 z, x ∈ E → Inward B S x := by
    by_cases h : z ∈ E
    · have h1 : OutNegative B S z.1 z.2 := hN h
      exact (h1.near D.body (D.wall z h) hS).mono fun x hx hxe ↦ hx (D.wall x hxe)
    filter_upwards [D.wallCompact.isClosed.isOpen_compl.mem_nhds h] with x hx
    exact fun h ↦ False.elim (hx h)
  have hzero : S z = 0 := by
    change expTest δ⁻¹ (strictModel u a δ a) = 0
    simp
  have hs' : ∀ᶠ x : ℝ × X in 𝓝 z, x.2 ∈ (chartAt (Vec d) p).source :=
    continuous_snd.continuousAt.eventually ((chartAt (Vec d) p).open_source.mem_nhds hs)
  have ht' : ∀ᶠ x : ℝ × X in 𝓝 z, x.1 ∈ Ioo (-b) b :=
    continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)
  have hm' : ∀ᶠ x in 𝓝 z, x ∈ F → f x ≤ f z := eventually_nhdsWithin_iff.mp hm
  refine ⟨S,hzero,?_,?_⟩
  · intro hne hzero'
    apply hne
    exact ContinuousLinearMap.ext fun v ↦ by
      have h := DFunLike.congr_fun (he.fderiv_eq.symm.trans hzero') v
      unfold Q at h
      rw [post_deriv ((expTest_smooth _).contDiffAt.of_le (by simp))
        ((strictModel_smooth _ _ _).contDiffAt.of_le (by simp)),strictModel_center,
        expTest_deriv,mul_zero,Real.exp_zero,one_mul,strictModel_deriv hf,zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_left (inv_pos.mpr hδ).ne'
  filter_upwards [hs',ht',hL.near D.body hS,hnear,hm',
    (coord_regular hs).continuousAt.eventually (strictModel_below hf hδ)] with x hx htx hl hn' hm'' hb
  refine ⟨coord_regular_comp hx hQ.contDiffAt,htx,hl,hn',?_⟩
  intro hF hne
  have hneq : c x ≠ a := by
    intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact hne (Prod.ext h₁ ((chartAt (Vec d) p).injOn hx hs h₂))
  apply expTest_negative (inv_pos.mpr hδ)
  exact hb hneq ((decode_germ hx f).eq_of_nhds.trans_le
    ((hm'' hF).trans_eq (decode_germ hs f).eq_of_nhds.symm))

end RobustWave
