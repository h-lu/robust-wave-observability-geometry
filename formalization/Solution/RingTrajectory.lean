module

public import Solution.RingCenter
public import Solution.SequenceCost

/-! Real scalar fields as trajectories in the frozen one-component target and exact sign and norm of the original residual. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {i j : Fin d} {x y a : Vec d} {t b L P A B M T D : ℝ}
    {u v : Cyl → ℝ} {p : Tone} {f g : ℝ × Vec d → ℝ} {z : ℝ × Vec d}

variable {Ω O : Set (Vec d)} {hΩ : SmoothDomain Ω}

def line : ℝ →L[ℝ] Vec 1 := ContinuousLinearMap.toSpanSingleton ℝ (axis 0)

theorem line_norm (s : ℝ) : ‖line s‖ = |s| := by
  change ‖s • (axis 0 : Vec 1)‖ = _
  simp [norm_smul,axis]

theorem scalar_mreg (hf : Sm f) :
    ContMDiff (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,Vec d)) 𝓘(ℝ,ℝ) ∞ f := by
  simpa +instances [← modelWithCornersSelf_prod,chartedSpaceSelf_prod,
    contMDiff_iff_contDiff] using hf

theorem scalar_lap (Ω : Set (Vec d)) {v : Vec d → ℝ} (hv : Sm v) (x : Vec d) :
    lap (flat Ω) v x = ∑ i : Fin d, δ₂ (axis i) (axis i) v x := by
  rw [flat_lap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hh : Carries (Prod.snd : ℝ × Vec d → Vec d) (0,axis i) (axis i) := by
    refine ⟨contDiff_snd,fun z ↦ ?_⟩
    rw [hasFDerivAt_snd.fderiv]
    rfl
  exact hh.second (y := (0,x)) hv.contDiffAt

theorem scalar_residual (Ω : Set (Vec d)) (g : ℝ × Vec d → ℝ) (hf : Sm f)
    (z : ℝ × Vec d) :
    residual (flat Ω) (scalar g) (line ∘ f) z = line (g z * f z - scalarBox f z) := by
  have hm := scalar_mreg hf
  have hl : spaceLap (flat Ω) (line ∘ f) z =
      line (lap (flat Ω) (fun y ↦ f (z.1,y)) z.2) := lap_map _ line (space_reg hm z.1 z.2)
  have hv : Sm (fun y ↦ f (z.1,y)) := hf.comp (contDiff_const.prodMk contDiff_id)
  have ht : dt (dt f) z = δ₂ (1:ℝ) 1 (fun t ↦ f (t,z.2)) z.1 := rfl
  change g z • line (f z) - -waveOp (flat Ω) (line ∘ f) z = _
  rw [waveOp,hl,scalar_lap Ω hv,dt_map line hm,dt_map line (dt_reg hm),Function.comp_apply,
    ht,← map_sub,← map_neg,← map_smul,← map_sub]
  simp [scalarBox,smul_eq_mul]

theorem scalar_residual_norm (Ω : Set (Vec d)) (g : ℝ × Vec d → ℝ) (hf : Sm f)
    (z : ℝ × Vec d) :
    ‖residual (flat Ω) (scalar g) (line ∘ f) z‖ = |scalarBox f z - g z*f z| := by
  rw [scalar_residual Ω g hf,line_norm,abs_sub_comm]

theorem Annulus.trajectory (H : Annulus P A B L M T D p u) (hL : 0 < L)
    (b : ℝ) (hΩ : SmoothDomain Ω) (ha : active i a L ⊆ O) (ho : O ⊆ Ω) :
    ∃ w : Traj hΩ.admissible 1, w.field = line ∘ spun i a b L u ∧
      tsupport w.field ⊆ univ ×ˢ O := by
  have hm := line.contDiff.contMDiff.comp (scalar_mreg (H.spun_reg hL i a b))
  have he : ∀ t, ∀ x ∈ frontier (flat Ω).D, (line ∘ spun i a b L u) (t,x) = 0 := by
    intro t x hx
    have hh : x ∉ active i a L := fun h ↦ hx.2
      (interior_maximal subset_closure hΩ.2.1 (ho (ha h)))
    rw [Function.comp_apply,H.spun_off (z := (t,x)) b hh,map_zero]
  refine ⟨⟨_,hm,he⟩,rfl,?_⟩
  change tsupport (line ∘ spun i a b L u) ⊆ _
  refine (closure_minimal ?_ (isClosed_univ.prod (active_closed i a L))).trans
    (prod_mono Subset.rfl ha)
  intro z hz
  refine ⟨mem_univ _,?_⟩
  by_contra hn
  apply hz
  rw [Function.comp_apply,H.spun_off (z := z) b hn,map_zero]

end Layers

end RobustWave
