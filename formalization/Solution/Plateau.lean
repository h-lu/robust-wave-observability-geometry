module

public import Solution.HalfPiece

/-! A buffer for testing and for transporting H² approximations back to the manifold. It is identically one on a neighborhood of the entire support of the first cutoff. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (m+1)) X]
    [MeasurableSpace X] {B : Body (m+1) X}
local notation "V" => Vec (m+1)
local notation "Iₘ" => 𝓘(ℝ, Vec (m+1))


variable {n : ℕ} {u : X → Vec n} {x : X} {y : Vec (m+1)}

structure Plateau {B : Body (m+1) X} (C : Piece B) where
  θ : V → ℝ
  reg : ContDiff ℝ ∞ θ
  bound : ∀ y, θ y ∈ Icc (0:ℝ) 1
  supp : tsupport θ ⊆ interior C.K
  one : ∀ x ∈ tsupport C.χ, ∀ᶠ y in 𝓝 (C.P.ψ.symm x), θ y = 1

variable {C : Piece B} {f : Vec (m+1) → ℝ}

theorem Piece.ψ_compact (C : Piece B) : IsCompact (C.P.ψ '' C.K) :=
  C.compact.image_of_continuousOn (C.P.ψ.continuousOn.mono (C.P.src.symm ▸ C.loc))

theorem Piece.χ_compact [T2Space X] (C : Piece B) : HasCompactSupport C.χ := by
  refine HasCompactSupport.of_support_subset_isCompact C.ψ_compact fun x hx ↦ ?_
  have h := subset_tsupport C.χ hx
  exact ⟨C.P.ψ.symm x,interior_subset (C.small (mem_image_of_mem _ h)),C.P.ψ.right_inv (C.supp h)⟩

theorem Piece.plateau [T2Space X] (C : Piece B) : Nonempty (Plateau C) := by
  have h := C.χ_compact.image_of_continuousOn (C.P.ψ.continuousOn_symm.mono C.supp)
  obtain ⟨θ,hr,hb,h1,_,hs⟩ :=
    h.exists_contDiff_cutoff_eventuallyEq_one isOpen_interior C.small
  exact ⟨⟨θ,hr,(fun y ↦ hb (mem_range_self y)),hs,fun _ hx ↦ h1 _ (mem_image_of_mem _ hx)⟩⟩

namespace Plateau
variable (R : Plateau C)

def push (f : V → ℝ) := C.P.ψ.target.indicator ((R.θ * f) ∘ C.P.ψ.symm)

theorem zero_out (h : x ∉ C.P.ψ.target) (f : V → ℝ) : R.push f x = 0 :=
  indicator_of_notMem h _

theorem inside (h : x ∈ C.P.ψ.target) (f : V → ℝ) :
    R.push f =ᶠ[𝓝 x] (R.θ * f) ∘ C.P.ψ.symm :=
  (C.P.ψ.open_target.eventually_mem h).mono fun _ hx ↦ indicator_of_mem hx _

theorem on_patch (h : y ∈ C.P.e.source) (f : V → ℝ) :
    R.push f (C.P.ψ y) = R.θ y * f y := by
  have hh : y ∈ C.P.ψ.source := C.P.src.symm ▸ h
  rw [(R.inside (C.P.to_patch h) f).eq_of_nhds,Function.comp_apply,C.P.ψ.left_inv hh,
    Pi.mul_apply]

theorem on_patch_near (h : y ∈ C.P.e.source) (f : V → ℝ) :
    R.push f ∘ C.P.ψ =ᶠ[𝓝 y] R.θ * f :=
  (C.P.e.open_source.eventually_mem h).mono fun _ hy ↦ R.on_patch hy f

theorem on_support (h : y ∈ C.P.e.source) (hs : C.P.ψ y ∈ tsupport C.χ) (f : V → ℝ) :
    R.push f ∘ C.P.ψ =ᶠ[𝓝 y] f := by
  have h₁ := R.one _ hs
  rw [C.P.ψ.left_inv (C.P.src.symm ▸ h)] at h₁
  filter_upwards [R.on_patch_near h f,h₁] with z hz hz'
  rw [hz,Pi.mul_apply,hz',one_mul]

theorem support_subset (f : V → ℝ) :
    Function.support (R.push f) ⊆ C.P.ψ '' interior C.K := by
  intro x hx
  have ht : x ∈ C.P.ψ.target := by_contra fun hn ↦ hx (R.zero_out hn f)
  refine ⟨C.P.ψ.symm x,R.supp (subset_tsupport _ ?_),C.P.ψ.right_inv ht⟩
  intro he
  apply hx
  rw [(R.inside ht f).eq_of_nhds,Function.comp_apply,Pi.mul_apply,he,zero_mul]

theorem outside [T2Space X] (h : x ∉ C.P.ψ.target) (f : V → ℝ) :
    R.push f =ᶠ[𝓝 x] (0 : X → ℝ) := by
  have hs := closure_minimal ((R.support_subset f).trans (image_mono interior_subset))
    C.ψ_compact.isClosed
  apply notMem_tsupport_iff_eventuallyEq.mp
  intro hn
  obtain ⟨y,hy,rfl⟩ := hs hn
  exact h (C.P.to_patch (C.loc hy))

theorem smooth [T2Space X] [IsManifold Iₘ ∞ X] (hf : ContDiff ℝ ∞ f) :
    ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (R.push f) := by
  intro x
  by_cases h : x ∈ C.P.ψ.target
  · have hc := (R.reg.mul hf).contMDiff
    exact ((hc _).comp x (C.P.regψ_inv h)).congr_of_eventuallyEq (R.inside h f)
  exact contMDiffAt_const.congr_of_eventuallyEq (R.outside h f)

theorem push_zero (hB : Admissible B) (hf : ∀ y : V, y 0 = 0 → f y = 0)
    (hx : x ∈ frontier B.D) : R.push f x = 0 := by
  by_cases h : x ∈ C.P.ψ.target
  · have h' := C.P.ψ.map_target h
    rw [C.P.src] at h'
    have hy := (C.P.wall_iff hB h').mp (by rwa [C.P.ψ.right_inv h])
    rw [(R.inside h f).eq_of_nhds,Function.comp_apply,Pi.mul_apply,hf _ hy,mul_zero]
  exact R.zero_out h f

end Plateau

end RobustWave
