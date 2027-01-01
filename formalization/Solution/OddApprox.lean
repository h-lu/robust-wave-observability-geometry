module

public import Solution.OddExtension
public import Solution.OddProjection

/-! Second order approximants with pointwise zero Dirichlet condition. Convergence is in the whole-space Sobolev norm to an extension of the half-space solution. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

open TauCeti TopologicalSpace
variable {m : ℕ}
local notation "V" => Vec (m+1)
local notation "N" => WithLp 2 (ℝ × Vec m)
local notation "H" => normalHalfSpace (E := Vec m) 0


local notation "G" => Wkp (volume : Measure N) ⊤ 2 2
local notation "D" => Wkp (volume : Measure V) ⊤ 2 2

variable {u : W1p0 volume (upper m) 2} {W : Wkp volume (upper m) 2 2}

theorem oddRep_half {w : N → ℝ} {v : V → ℝ}
    (hw : ∀ᵐ x ∂volume.restrict H, w x = v (normalJoin m x) ∧
      w (normalLinearReflection (Vec m) x) = -v (normalJoin m x)) :
    oddRep w =ᵐ[volume.restrict (upper m)] v := by
  have he : MeasurePreserving (normalJoin m).symm (volume.restrict (upper m))
      (volume.restrict H) := by
    have h : (upper m : Set V) = (normalJoin m).symm ⁻¹' (H : Set N) := by
      rw [normalJoin_pre]
      ext x
      simp only [mem_preimage,LinearIsometryEquiv.apply_symm_apply]
    rw [h]
    exact (normalJoin m).symm.measurePreserving.restrict_preimage (H).isOpen.measurableSet
  filter_upwards [he.quasiMeasurePreserving.ae hw] with x hx'
  rw [oddRep]
  rw [hx'.1,show flipJoin m x = normalLinearReflection (Vec m) ((normalJoin m).symm x) from
    rfl,hx'.2,LinearIsometryEquiv.apply_symm_apply]
  ring

theorem oddPull_half {w : G}
    (hw : ∀ᵐ x ∂volume.restrict H, Wkp.value 2 w x = W1p.value u.val (normalJoin m x) ∧
      Wkp.value 2 w (normalLinearReflection (Vec m) x) = -W1p.value u.val (normalJoin m x)) :
    Wkp.value 2 (oddPull m w) =ᵐ[volume.restrict (upper m)] W1p.value u.val := by
  exact EventuallyEq.trans (ae_restrict_of_ae (oddPull_value w)) (oddRep_half hw)

theorem oddPull_smooth (w : G) {f : N → ℝ}
    (hv : Wkp.value 2 w =ᵐ[volume.restrict (⊤ : Opens N)] f) :
    Wkp.value 2 (oddPull m w) =ᵐ[volume] oddRep f := by
  refine (oddPull_value w).trans ?_
  filter_upwards [(normalJoin m).symm.measurePreserving.quasiMeasurePreserving.ae (topAE hv),
    (flipJoin m).measurePreserving.quasiMeasurePreserving.ae (topAE hv)] with x h h'
  rw [oddRep,oddRep,h,h']

theorem dirichlet_approx (h : Wkp.lowerOrder 1 W = u.val) :
    ∃ (Z : D) (z : ℕ → D) (f : ℕ → V → ℝ),
      Wkp.value 2 Z =ᵐ[volume.restrict (upper m)] W1p.value u.val ∧
      Tendsto z atTop (𝓝 Z) ∧
      ∀ j, ContDiff ℝ ∞ (f j) ∧ (∀ x : V, x 0 = 0 → f j x = 0) ∧
        Wkp.value 2 (z j) =ᵐ[volume] f j := by
  obtain ⟨w,hw⟩ := product_extension h
  obtain ⟨v,g,hg,hv,hlim⟩ := Wkp.exists_contDiff_approximation (by norm_num) 2 w
  refine ⟨oddPull m w,oddPull m ∘ v,fun j ↦ oddRep (g j),oddPull_half hw,
    ((oddPull m).continuous.tendsto w).comp hlim,fun j ↦ ?_⟩
  exact ⟨oddRep_cont (hg j),oddRep_vanish (g j),oddPull_smooth _ (hv j)⟩

end RobustWave
