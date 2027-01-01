module

public import Solution.VectorGreen
public import Solution.Cutoff

/-! Smooth representatives on the ambient product agreeing on a neighborhood of the whole closed slab. Only the equation on the original slab is used. -/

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

omit [IsManifold (Iₑ d) ∞ X] in
theorem lap_germ (B : Body d X) {v : X → E} (h : u =ᶠ[𝓝 x] v) : lap B u x = lap B v x := by
  let c := chartAt (Vec d) x
  have he : (fun z : ℝ × Vec d ↦ u (c.symm z.2)) =ᶠ[𝓝 ((0:ℝ),c x)]
      (fun z ↦ v (c.symm z.2)) :=
    h.comp_tendsto (g := fun z : ℝ × Vec d ↦ c.symm z.2) (by
      have ht : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
        simpa [c] using (c.symm.continuousAt (mem_chart_target _ _)).tendsto
      exact ht.comp continuousAt_snd.tendsto)
  unfold lap
  dsimp only
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ congrArg (_ • ·) ?_
  exact hess_congr he _ _ _ _

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] in
theorem time_reg (h : ContMDiff (Iₛ d) 𝓘(ℝ,E) ∞ W) (x : X) :
    ContDiff ℝ ∞ (fun t ↦ W (t,x)) :=
  (h.comp (contMDiff_id.prodMk contMDiff_const)).contDiff

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] in
theorem space_reg (h : ContMDiff (Iₛ d) 𝓘(ℝ,E) ∞ W) (t : ℝ) :
    ContMDiff (Iₑ d) 𝓘(ℝ,E) ∞ (fun x ↦ W (t,x)) :=
  h.comp (contMDiff_const.prodMk contMDiff_id)

def dt {A : Type*} (w : ℝ × A → E) (z : ℝ × A) :=
  deriv (fun s ↦ w (s,z.2)) z.1

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] in
theorem dt_germ {W' : ℝ × X → E} (h : W =ᶠ[𝓝 z] W') :
    dt W =ᶠ[𝓝 z] dt W' := by
  filter_upwards [h.eventually_nhds] with v hv
  have he : (fun s ↦ W (s,v.2)) =ᶠ[𝓝 v.1] fun s ↦ W' (s,v.2) :=
    (show W =ᶠ[𝓝 v] W' from hv).comp_tendsto (g := fun s ↦ (s,v.2))
      (continuousAt_id.prodMk continuousAt_const).tendsto
  exact he.deriv_eq

variable [T2Space X] [SecondCountableTopology X]

theorem Smooth.globalize (hu : Smooth B b U) (hB : Admissible B) :
    ∃ f, ContMDiff (Iₛ d) 𝓘(ℝ,ℝ) ∞ f ∧ ∀ z ∈ J b ×ˢ B.D, f =ᶠ[𝓝 z] U := by
  obtain ⟨A,ho,hs,hr⟩ := hu
  let := ChartedSpace.locallyCompactSpace (Vec d) X
  obtain ⟨χ,hz,he,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (Iₛ d)
    ho.isClosed_compl (isClosed_Icc.prod hB.2.1.isClosed) (disjoint_compl_left.mono_right hs) (n := ⊤)
  refine ⟨fun z ↦ χ z * U z,contMDiff_of_tsupport ?_,?_⟩
  · intro z ht
    have hh : z ∈ A := by
      by_contra hh'
      have h₀ : χ =ᶠ[𝓝 z] (0 : ℝ × X → ℝ) := hz.filter_mono (nhds_le_nhdsSet hh')
      exact notMem_tsupport_iff_eventuallyEq.mpr h₀
        (tsupport_mul_subset_left (f := (χ : ℝ × X → ℝ)) (g := U) ht)
    exact (χ.contMDiff z).smul (hr.contMDiffAt (ho.mem_nhds hh))
  · intro z h
    filter_upwards [he.filter_mono (nhds_le_nhdsSet h)] with w hw
    exact (congrArg (· * U w) hw).trans (one_mul _)

end RobustWave
