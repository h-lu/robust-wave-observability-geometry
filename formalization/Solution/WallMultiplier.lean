module

public import Solution.WallPatch
public import Solution.SlabSmooth
public import Solution.Green

/-! A global spatial multiplier pointing outwards everywhere on the physical boundary, including the possibility that the boundary is empty. -/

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

variable {w v : ℝ × X → Vec n} {A : Potential X n} {φ : X → Vec n}


theorem normalD_slice (B : Body d X) (t : ℝ) (x : X)
    (h : ContMDiffAt (Iₛ d) 𝓘(ℝ,ℝ) ∞ U (t,x)) :
    let ρ := wallLevel B x
    normalD B (fun q ↦ U (t,q)) x =
      (normalScale B x ρ (chartAt (Vec d) x x))⁻¹ * normalValue B x ρ U (t,x) := by
  let c := chartAt (Vec d) x
  have hd : DifferentiableAt ℝ (localField x U) (t,c x) :=
    (smooth_preferred h).differentiableAt (by norm_num)
  have he := hd.hasFDerivAt.comp (c x) ((hasFDerivAt_const t (c x)).prodMk
    (hasFDerivAt_id _))
  simp only [normalD,unitOut,normalValue,map_smul,smul_eq_mul]
  rw [show (fun q ↦ U (t,q)) ∘ c.symm = localField x U ∘ (fun y ↦ (t,y)) from rfl,he.fderiv]
  rfl

theorem Admissible.inward_slice (hB : Admissible B) (hx : x ∈ frontier B.D)
    (h : ContMDiffAt (Iₛ d) 𝓘(ℝ,ℝ) ∞ U (t,x))
    (hi : Inward B U (t,x)) : normalD B (fun q ↦ U (t,q)) x < 0 := by
  have hd := hB.wallLevel_defines hx
  rw [normalD_slice B t x h]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (normalScale_pos B (mem_chart_target _ _) hd.2.2.1))
    (hi _ hd)

variable [T2Space X] [SecondCountableTopology X]


theorem Admissible.wall_multiplier (hB : Admissible B) :
    ∃ (a : X → ℝ) (c : ℝ), ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ a ∧
      0 < c ∧ ∀ x ∈ frontier B.D, c ≤ normalD B a x := by
  let S := J 1 ×ˢ frontier B.D
  have hc : IsCompact S := isCompact_Icc.prod hB.wall_compact
  have D : PairData B 1 S S := ⟨hB,hc,prod_mono Subset.rfl hB.frontier_sub,hc,
    Subset.rfl,fun _ h ↦ h.2⟩
  obtain ⟨f,hf,hi⟩ := D.wall_correction
  obtain ⟨g,hg,he⟩ := hf.globalize hB
  let a (x : X) := -g (0,x)
  have ha : ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ a := (space_reg hg 0).neg
  have hp (x : X) (hx : x ∈ frontier B.D) : 0 < normalD B a x := by
    have hz : (0,x) ∈ S := ⟨by simp [J],hx⟩
    have hn := hB.inward_slice hx (hg (0,x)) ((hi _ hz).congr (he _ (D.inside hz)).symm)
    have hd := (field_reg_at (mem_chart_source (Vec d) x) (space_reg hg 0 x)).differentiableAt
      (by simp)
    change 0 < fderiv ℝ (-((fun q ↦ g (0,q)) ∘ (chartAt (Vec d) x).symm))
      (chartAt (Vec d) x x) _
    rw [hd.hasFDerivAt.neg.fderiv,neg_apply]
    exact neg_pos.mpr hn
  obtain ⟨c,hc',hb⟩ := hB.wall_compact.exists_forall_le' (hB.normalD_continuous ha) hp
  exact ⟨a,c,ha,hc',hb⟩

end RobustWave
