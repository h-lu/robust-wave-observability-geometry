module

public import Solution.WallPatch

/-! Strict differential inequalities everywhere required, shifted below zero before adding a small multiple. -/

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

def timeSquare (z : ℝ × X) := z.1^2

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem smooth_timeSquare (B : Body d X) (b : ℝ) : Smooth B b timeSquare := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ ↦ t ^ 2) :=
    contMDiff_iff_contDiff.mpr (contDiff_id.pow 2)
  exact smooth_of_global B b (h.comp contMDiff_fst)

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem timeSquare_diff (a v : ℝ × Vec d) :
    fderiv ℝ (fun z : ℝ × Vec d ↦ z.1 ^ 2) a v = 2 * a.1 * v.1 := by
  rw [((hasFDerivAt_fst (𝕜 := ℝ) (p := a)).pow 2).fderiv]
  simp

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem timeSquare_lit (B : Body d X) (z : ℝ × X) : Lit B timeSquare z := by
  intro v _
  change 0 < hess B z.2 (fun w ↦ w.1 ^ 2) (coord z.2 z) (1,v) (1,v)
  simp only [hess,timeSquare_diff,mul_one,mul_zero,sub_zero]
  rw [((hasFDerivAt_fst (𝕜 := ℝ) (p := coord (d := d) z.2 z)).const_mul 2).fderiv]
  norm_num

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem timeSquare_normal (B : Body d X) (z : ℝ × X) (ρ : Vec d → ℝ) :
    normalValue B z.2 ρ timeSquare z = 0 := by
  have hh : localField (d := d) z.2 timeSquare = fun w ↦ w.1 ^ 2 := rfl
  simp [normalValue,hh,timeSquare_diff]

theorem PairData.background (D : PairData B b H E) :
    ∃ g, Smooth B b g ∧ (∀ z ∈ H, Lit B g z) ∧ (∀ z ∈ E, Inward B g z) ∧
      ∀ z ∈ H, g z < 0 := by
  obtain ⟨ψ,hψ,hN⟩ := D.wall_correction
  have hs := smooth_timeSquare B b
  have hu := Lit.uniform D.body D.compact D.inside hs hψ (fun z _ ↦ timeSquare_lit B z)
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hl⟩ := (hpos.and (hu.filter_mono nhdsWithin_le_nhds)).exists
  let u := vary r timeSquare ψ
  have hd : Smooth B b u := hs.vary hψ r
  have hi (z : ℝ × X) (hz : z ∈ E) : Inward B u z := by
    apply (inward_iff _ _ _).mpr
    intro ρ hρ
    unfold u
    have h := D.inside (D.sub hz)
    rw [normalValue_vary B ρ ((hs.preferred h).of_le (by simp))
      ((hψ.preferred h).of_le (by simp)),timeSquare_normal,zero_add]
    exact mul_neg_of_pos_of_neg hr (hN z hz ρ hρ)
  obtain ⟨C,hC⟩ := D.compact.exists_bound_of_continuousOn (hd.continuousOn.mono D.inside)
  let g := fun _ : ℝ × X ↦ -(C+1)
  have hg : Smooth B b g := smooth_const _ _ _
  have hloc (x : X) : localField (d := d) x g = fun _ ↦ -(C+1) := rfl
  refine ⟨_,hd.vary hg 1,?_,?_,?_⟩
  · intro z hz v hv
    refine (hl z hz v hv).trans_eq ?_
    have he := vary_hess B z.2 ((hd.preferred (D.inside hz)).of_le (by simp))
      ((hg.preferred (D.inside hz)).of_le (by simp)) 1 (1,v) (1,v)
    have hconst : hess B z.2 (localField z.2 g) (coord z.2 z) (1,v) (1,v) = 0 := by
      simp [hess,hloc]
    rw [hconst,mul_zero,add_zero] at he
    exact he.symm
  · intro z hz
    apply (inward_iff _ _ _).mpr
    intro ρ hρ
    have h := D.inside (D.sub hz)
    rw [normalValue_vary B ρ ((hd.preferred h).of_le (by simp))
      ((hg.preferred h).of_le (by simp))]
    have hv : normalValue B z.2 ρ g z = 0 := by simp [normalValue,hloc]
    rw [hv,mul_zero,add_zero]
    exact hi z hz ρ hρ
  · intro z hz
    have hu' := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hC z hz)
    unfold vary g
    linarith

end RobustWave
