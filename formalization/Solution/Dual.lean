module

public import Solution.Volume

/-! The inhomogeneous dual norm on the test core and the genuine L² velocity embedding. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X}
    {b s t : ℝ} {u p : ℝ × X → Vec n}

theorem minusOne_nonneg (B : Body d X) (v : (X → Vec n) → ℝ) :
    0 ≤ minusOne B v := by
  apply Real.sSup_nonneg
  rintro _ ⟨φ,_,_,rfl⟩
  exact abs_nonneg _

theorem minusOne_le {v : (X → Vec n) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ φ, Test B φ → h1 B φ ≤ 1 → |v φ| ≤ C) : minusOne B v ≤ C := by
  refine Real.sSup_le ?_ hC
  rintro _ ⟨φ,hφ,hφ',rfl⟩
  exact h φ hφ hφ'

theorem DualData.bound {v : (X → Vec n) → ℝ} (hv : DualData B v)
    {φ : X → Vec n} (hφ : Test B φ) (h : h1 B φ ≤ 1) : |v φ| ≤ minusOne B v := by
  obtain ⟨C,hC,hbound⟩ := hv.2
  refine le_csSup ⟨C,?_⟩ ⟨φ,hφ,h,rfl⟩
  rintro _ ⟨ψ,hψ,hψ',rfl⟩
  exact (hbound ψ hψ).trans (mul_le_of_le_one_right hC hψ')

section Path
omit [TopologicalSpace X]
variable {F : Type*} [NormedAddCommGroup F] {μ : Measure X} {w : ℝ × X → F}

theorem PathL2.slice (hw : PathL2 μ b w) (ht : t ∈ J b) :
    MemLp (fun x ↦ w (t,x)) 2 μ := by
  obtain ⟨U,_,hu⟩ := hw.2
  exact (Lp.memLp (U t)).ae_eq (hu t ht).symm

theorem PathL2.l2_continuous (hw : PathL2 μ b w) :
    ContinuousOn (fun t ↦ l2 μ (fun x ↦ w (t,x))) (J b) := by
  obtain ⟨U,hU,hu⟩ := hw.2
  exact hU.norm.congr fun t ht ↦ l2_norm_of_rep (hu t ht)

theorem PathL2.slice_tendsto (hw : PathL2 μ b w) (ht : t ∈ J b) :
    Tendsto (fun s ↦ l2 μ (fun x ↦ w (s,x) - w (t,x))) (𝓝[J b] t) (𝓝 0) := by
  obtain ⟨U,hU,hu⟩ := hw.2
  have h : Tendsto (fun s ↦ ‖U s-U t‖) (𝓝[J b] t) (𝓝 0) := by
    simpa using ((hU t ht).tendsto.sub (tendsto_const_nhds (x := U t))).norm
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (l2_norm_of_rep (((hu s hs).sub (hu t ht)).trans
    (Lp.coeFn_sub (U s) (U t)).symm)).symm

end Path

theorem pair_rep {U : Lp (Vec n) 2 B.vol} (hu : (fun x ↦ p (t,x)) =ᵐ[B.vol] U)
    {φ : X → Vec n} (hφ : MemLp φ 2 B.vol) :
    pair B p t φ = ⟪U,hφ.toLp φ⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu,hφ.coeFn_toLp] with x hx hx'
  simp only [hx,hx']

theorem pair_bound {φ : X → Vec n} (ht : MemLp (fun x ↦ p (t,x)) 2 B.vol)
    (hφ : MemLp φ 2 B.vol) :
    |pair B p t φ| ≤ l2 B.vol (fun x ↦ p (t,x)) * h1 B φ := by
  rw [pair_rep ht.coeFn_toLp.symm hφ,l2_eq_norm ht]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((l2_eq_norm hφ).symm.le.trans (h1_dom_l2 B φ)) (norm_nonneg _))

variable [OpensMeasurableSpace X] [T2Space X]

theorem pair_dualData (hB : VolumeFacts B) (ht : MemLp (fun x ↦ p (t,x)) 2 B.vol) :
    DualData B (pair B p t) := by
  constructor
  · intro φ ψ hφ hψ a
    have hf := hφ.memLp hB
    have hg := hψ.memLp hB
    rw [pair_rep ht.coeFn_toLp.symm ((hf.const_smul a).add hg),
      pair_rep ht.coeFn_toLp.symm hf,pair_rep ht.coeFn_toLp.symm hg,
      MemLp.toLp_add (hf.const_smul a) hg,MemLp.toLp_const_smul a hf,inner_add_right,real_inner_smul_right]
  · exact ⟨_,l2_nonneg _ _,fun _ hφ ↦ pair_bound ht (hφ.memLp hB)⟩

theorem pair_minusOne (hB : VolumeFacts B) (ht : MemLp (fun x ↦ p (t,x)) 2 B.vol) :
    minusOne B (pair B p t) ≤ l2 B.vol (fun x ↦ p (t,x)) := by
  apply minusOne_le (l2_nonneg _ _)
  intro φ hφ h1φ
  exact (pair_bound ht (hφ.memLp hB)).trans (mul_le_of_le_one_right (l2_nonneg _ _) h1φ)

theorem pair_sub_bound (hB : VolumeFacts B) (hs : MemLp (fun x ↦ p (s,x)) 2 B.vol)
    (ht : MemLp (fun x ↦ p (t,x)) 2 B.vol) :
    minusOne B (pair B p s - pair B p t) ≤ l2 B.vol (fun x ↦ p (s,x) - p (t,x)) := by
  apply minusOne_le (l2_nonneg _ _)
  intro φ hφ h1φ
  have hf := hφ.memLp hB
  change |pair B p s φ - pair B p t φ| ≤
    l2 B.vol ((fun x ↦ p (s,x)) - fun x ↦ p (t,x))
  rw [pair_rep hs.coeFn_toLp.symm hf,pair_rep ht.coeFn_toLp.symm hf,
    ← inner_sub_left,l2_eq_norm (hs.sub ht),MemLp.toLp_sub hs ht]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
    ((l2_eq_norm hf).symm.le.trans ((h1_dom_l2 B φ).trans h1φ)))

theorem PathL2.dualPath (hp : PathL2 B.vol b p) (hB : VolumeFacts B) :
    DualPath B b (pair B p) := by
  intro t ht
  refine ⟨pair_dualData hB (hp.slice ht),squeeze_zero'
    (.of_forall fun _ ↦ minusOne_nonneg _ _) ?_ (hp.slice_tendsto ht)⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact pair_sub_bound hB (hp.slice hs) (hp.slice ht)

theorem Energy.weak {V : Potential X n} {q : ℝ × X → ℝ}
    (h : Energy B b V u p q) (hB : VolumeFacts B) :
    Weak B b V u (pair B p) := ⟨h.1.1,h.2.1.dualPath hB,h.2.2⟩

theorem Energy.xNorm_le_eNorm {V : Potential X n} {q : ℝ × X → ℝ}
    (h : Energy B b V u p q) (hB : VolumeFacts B) (ht : t ∈ J b) :
    xNorm B u (pair B p) t ≤ eNorm B u p q t := by
  apply Real.sqrt_le_sqrt
  exact le_trans (add_le_add le_rfl
    (pow_le_pow_left₀ (minusOne_nonneg _ _) (pair_minusOne hB (h.2.1.slice ht)) 2))
    (le_add_of_nonneg_right (sq_nonneg _))

end RobustWave
