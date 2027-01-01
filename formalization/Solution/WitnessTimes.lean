module

public import Solution.WitnessConsequences

/-! Invisible waves near rotating witnesses exclude all finite-ball estimates on the whole thin tube. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
universe u
variable {d n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {b : ℝ} {F W G : Set (ℝ × X)} {O Z : Set X}
variable [IsManifold (Iₑ d) ∞ X] [T2Space X] [BorelSpace X] [SecondCountableTopology X]

theorem excludes_all_of_stays (hB : Admissible B) (hb : 0 < b) (hn : 0 < n)
    (ho : RelOpen B.D O) (hz : Disjoint (Prod.snd '' F) (closure O))
    (h : RealizesWitness B b F ∨ Localizes B b F) : ¬ AllBalls B b (J b ×ˢ O) n := by
  have hd := ho.subset
  have hc := hB.2.1.of_isClosed_subset isClosed_closure (closure_minimal hd hB.2.1.isClosed)
  have hm := ho.measurable hB.2.1.isClosed.measurableSet
  rcases h with hr|hl
  · have he : Disjoint F (J b ×ˢ closure O) :=
      disjoint_left.mpr fun _ hi hj ↦ disjoint_left.mp hz (mem_image_of_mem _ hi) hj.2
    obtain ⟨σ,hσ,V,u,hi⟩ := hr _ (isCompact_Icc.prod hc) he
    exact hi.no_allBalls hB hb hn (le_add_of_nonneg_right hσ.le)
      (measurableSet_Icc.prod hm) (prod_mono Subset.rfl hd) (prod_mono Subset.rfl subset_closure)
  exact (hl _ hc hz 0).no_allBalls hB hb hn hm hd subset_closure

namespace DiskUpper
open Real Rotating
variable {a r : ℝ} {e : Vec 2}

def RotatingSolutions : Prop :=
  ∀ a ∈ Ioo (0:ℝ) (1/1000), ∀ e : Vec 2, ‖e‖ = 1 →
    ∀ b : ℝ, 0 < b → fullTime b ≤ π / rate a →
      RealizesWitness disk b (region e a b) ∨ Localizes disk b (region e a b)

theorem of_witness_solutions
    (h : ∀ b, 0 < b → ∀ F, Stays disk b F → RealizesWitness disk b F ∨ Localizes disk b F) :
    RotatingSolutions := by
  intro a ha e he b hb _
  apply h b hb
  have hw := region_witness (a := a) ⟨ha.1,by linarith [ha.2]⟩ he hb
  exact hw.stays (prod_mono Subset.rfl (by rintro _ ⟨z,hz,rfl⟩; exact hz.1.2))
    (prod_mono Subset.rfl inter_subset_right)

theorem tube_timeAll_lower (h : RotatingSolutions) (ha : a ∈ Ioo (0:ℝ) (1/1000))
    (hn : 0 < n) (he : ‖e‖ = 1) (hr : r ∈ Ioc 0 a) :
    ENNReal.ofReal (π/a - timeError) ≤ timeAll disk (tube a r e) n := by
  apply le_sInf
  rintro _ ⟨b,⟨hb,hh⟩,rfl⟩
  apply ENNReal.ofReal_le_ofReal
  apply (sub_le_sub_left timeError_ge _).trans ((rotation_time_bound ha.1).trans _)
  by_contra! ht
  have ho := (tube_mem_windows (a := a) ⟨ha.1,by linarith [ha.2]⟩ hr.1 he).1
  have hd := region_separated (a := a) ⟨ha.1,by linarith [ha.2]⟩ he hr.2 ht.le
  exact excludes_all_of_stays disk_admissible hb hn ho
    (disjoint_left.mpr fun _ hi ↦ (hd hi).2) (h a ha e he b hb ht.le) hh

theorem conclusion (h : RotatingSolutions) : Goal.theorem_13_1 := by
  refine ⟨fun _ hw hc ↦ disk_finite_iff hw hc,timeError,1/1000,timeError_pos,
    by norm_num,by norm_num,?_⟩
  intro a ha
  refine ⟨sharp_beta ha,fun n hn ↦ ⟨⟨?_,worst_timeAll_upper ha hn⟩,
    fun _ he _ hr ↦ tube_timeAll_lower h ha hn he hr⟩⟩
  have he : ‖(axis 0 : Vec 2)‖ = 1 := by simp [axis]
  have ht := tube_mem_windows (a := a) ⟨ha.1,by linarith [ha.2]⟩ ha.1 he
  exact (tube_timeAll_lower h ha hn he ⟨ha.1,le_rfl⟩).trans (le_sSup (mem_image_of_mem _ ht))

end DiskUpper

end RobustWave
