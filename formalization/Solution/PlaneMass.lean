module

public import Solution.EarlyControl

/-! Flux inequalities integrated on the actual open slab. Boundary values and cutoff tails do not contribute to the observation integral. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Aperture
open Real
open scoped FourierTransform
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {ξ η x : Vec d} {b t : ℝ} {Ω K S : Set (Vec d)}
    {f g : Vec d → ℂ} {u v : ℝ × Vec d → ℂ}
open Layers Layer
variable {e : Vec d} {z : ℝ × Vec d} {r a s m ρ : ℝ}
open Beam
namespace Cut
variable (C : Cut Ω K b) {p : Vec d}

local notation "λ₀" => Measure.prod (volume : Measure ℝ) (volume : Measure (Vec d))

theorem slab_open (b : ℝ) (Ω : Set (Vec d)) :
    slab (flat Ω).vol b = λ₀.restrict (J b ×ˢ Ω) :=
  Measure.prod_restrict _ _

theorem exterior_open (b : ℝ) (Ω K : Set (Vec d)) :
    (slab (flat Ω).vol b).restrict (J b ×ˢ (Ω \ K)) = λ₀.restrict (J b ×ˢ (Ω \ K)) := by
  rw [slab_open,Measure.restrict_restrict_of_subset (Set.prod_mono Subset.rfl sdiff_subset)]

theorem early_open :
    (slab (flat Ω).vol b).restrict (C.early ×ˢ (flat Ω).D) =
      λ₀.restrict (C.early ×ˢ Ω) := by
  rw [slab_open]
  change (λ₀.restrict (J b ×ˢ Ω)).restrict (C.early ×ˢ closure Ω) = _
  rw [Measure.restrict_restrict ((show MeasurableSet C.early from measurableSet_Icc).prod (isClosed_closure (s := Ω)).measurableSet),
    prod_inter_prod,inter_eq_self_of_subset_left C.early_sub,inter_eq_self_of_subset_right subset_closure]

theorem mass_sub {χ : Vec d → ℝ} {U : Set (Vec d)} (hχ : Set.range χ ⊆ Icc 0 1)
    (hs : tsupport χ ⊆ U) (hi : Strip (localize χ u))
    (hm : IntegrableOn (fun z ↦ ‖u z‖^2) (J b ×ˢ U) λ₀) :
    mass (localize χ u) b ≤ ∫ z in J b ×ˢ U, ‖u z‖^2 ∂λ₀ := by
  have he : (∫ z in J b ×ˢ U, ‖localize χ u z‖^2 ∂λ₀) = mass (localize χ u) b := by
    rw [mass,← slab_cylinder]
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    have htm : ∀ᵐ z : ℝ × Vec d ∂slab volume b, z ∈ J b ×ˢ univ := by
      rw [slab_eq]
      exact ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)
    filter_upwards [htm] with z hz hn
    have h : z.2 ∉ tsupport χ := fun hx ↦ hn ⟨hz.1,hs hx⟩
    simp [localize,spatial,image_eq_zero_of_notMem_tsupport h]
  rw [← he]
  have hf := hi.square b
  rw [slab_eq] at hf
  refine integral_mono (IntegrableOn.mono_set hf (prod_mono Subset.rfl (subset_univ U))) hm ?_
  intro z
  have h := hχ (mem_range_self z.2)
  dsimp only
  rw [localize,Pi.mul_apply,norm_mul,spatial,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1]
  exact pow_le_pow_left₀ (mul_nonneg h.1 (norm_nonneg _)) (mul_le_of_le_one_left (norm_nonneg _) h.2) 2

theorem early_sub_mass (hK : IsCompact K) (hk : K ⊆ Ω) (hu : Sm u)
    (hi : IntegrableOn (fun z ↦ ‖u z‖^2) (J b ×ˢ Ω) λ₀) :
    (∫ z in C.early ×ˢ Ω, ‖u z‖^2 ∂λ₀) ≤
      (∫ t in C.early, ∫ x, ‖localize C.χ u (t,x)‖^2) +
        ∫ z in J b ×ˢ (Ω \ K), ‖u z‖^2 ∂λ₀ := by
  have he : (∫ z in C.early ×ˢ K, ‖u z‖^2 ∂λ₀) ≤
      (∫ t in C.early, ∫ x, ‖localize C.χ u (t,x)‖^2) := by
    have hf := (C.localize_strip hu).square b
    rw [slab_eq] at hf
    have hh := IntegrableOn.mono_set hf (prod_mono C.early_sub Subset.rfl)
    have ha : EqOn (fun z ↦ ‖u z‖^2) (fun z ↦ ‖localize C.χ u z‖^2) (C.early ×ˢ K) := by
      intro z hz
      simp [localize,spatial,C.one _ hz.2]
    rw [setIntegral_congr_fun ((show MeasurableSet C.early from measurableSet_Icc).prod hK.measurableSet) ha]
    refine le_trans (setIntegral_mono_set hh (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hx ↦ ⟨hx.1,mem_univ _⟩)) ?_
    rw [setIntegral_prod _ hh]
    simp
  have hs : (C.early ×ˢ Ω) \ (C.early ×ˢ K) ⊆ J b ×ˢ (Ω \ K) :=
    fun _ hz ↦ ⟨C.early_sub hz.1.1,hz.1.2,fun hk ↦ hz.2 ⟨hz.1.1,hk⟩⟩
  have ho := setIntegral_mono_set (hi.mono_set (prod_mono Subset.rfl (sdiff_subset (t := K))))
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ hx ↦ hs hx)
  rw [setIntegral_sdiff ((show MeasurableSet C.early from measurableSet_Icc).prod hK.measurableSet)
    (hi.mono_set (prod_mono C.early_sub Subset.rfl)) (prod_mono Subset.rfl hk)] at ho
  linarith

end Cut

end Aperture

end RobustWave
