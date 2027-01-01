module

public import Solution.OpticalFlow

/-! The travel and slice coordinates have invertible spatial derivative at zero travel. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p : X} {x y u v w : Vec d} {s t : ℝ}

variable {a a₀ c : Phase d} {z : View d} {ρ : Vec d → ℝ}
open scoped Classical
variable {l : Vec d →L[ℝ] ℝ} {σ : ℝ}

namespace Optics
variable {ξ : Vec d} {u₀ : Vec d}
namespace Lens
variable (L : Lens B p x v ρ σ) {b : BundleRay d} {j : Lane d}
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include L hB


theorem valid_near :
    ∀ᶠ b in 𝓝 (v,x,(0:ℝ)), L.A.Valid (L.emit b) :=
  (L.emit_near hB).self_of_nhds.continuousAt.eventually L.A.near

omit L hB [IsManifold (Iₑ d) ∞ X] in
theorem emit_df {L : Lens B p x v ρ σ}
    (hf : SmAt (seed B p x ρ σ) (b.1,b.2.1)) (u : Phase d) (s : ℝ) :
    fderiv ℝ L.emit b (u.1,u.2,s) =
      (fderiv ℝ (seed B p x ρ σ) (b.1,b.2.1) u,s) := by
  have hid := hasFDerivAt_id (𝕜:=ℝ) b
  have hh := (hf.differentiableAt (by simp)).hasFDerivAt.comp b (hid.fst.prodMk hid.snd.fst)
  have he : HasFDerivAt L.emit _ b := hh.prodMk hid.snd.snd
  exact DFunLike.congr_fun he.fderiv _

omit L hB [IsManifold (Iₑ d) ∞ X] in
theorem seed_fst (hf : SmAt (seed B p x ρ σ) a) (u : Phase d) :
    (fderiv ℝ (seed B p x ρ σ) a u).1 = u.2 :=
  (DFunLike.congr_fun ((hf.differentiableAt (by simp)).hasFDerivAt.fst.unique
    (hasFDerivAt_id (𝕜:=ℝ) a).snd) u)

theorem pos_df :
    ∀ᶠ b in 𝓝 (v,x,(0:ℝ)), ∀ (u : Phase d) (s : ℝ),
      fderiv ℝ L.pos b (u.1,u.2,s) =
        fderiv ℝ L.A.pos (L.emit b) (fderiv ℝ (seed B p x ρ σ) (b.1,b.2.1) u,0) +
          s • L.speed b := by
  have ht : Tendsto (fun a : BundleRay d ↦ (a.1,a.2.1)) (𝓝 (v,x,(0:ℝ))) (𝓝 (v,x)) :=
    continuousAt_fst.prodMk_nhds continuousAt_snd.fst
  filter_upwards [L.valid_near hB,L.emit_near hB,ht.eventually (L.start_unit hB)]
    with b hv he hf
  intro u s
  change fderiv ℝ (L.A.pos ∘ L.emit) b _ = _
  rw [fderiv_comp _ (L.A.pos_reg.differentiable (by simp) _) (he.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,emit_df hf.1 u s]
  have hh (a : Phase d) : (a,s) = (a,(0:ℝ)) + s • (0,1) := by simp
  rw [hh,map_add,map_smul,hv.pos_df]
  rfl

theorem beam_df (j : Lane d) :
    fderiv ℝ L.beam (v,x,0) (0,j) = (j.1 + j.2 • start B p x ρ σ (v,x),
      fderiv ℝ ρ x j.1) := by
  have hh := (L.beam_near hB).self_of_nhds
  have hd := (hh.differentiableAt (by simp)).hasFDerivAt
  have hp := (L.pos_df hB).self_of_nhds ((0:Vec d),j.1) j.2
  have h₀ : L.emit (v,x,0) = (seed B p x ρ σ (v,x),0) := rfl
  rw [h₀,L.A.pos_initial,seed_fst (L.start_unit hB).self_of_nhds.1,L.speed_zero] at hp
  have hc := (L.ok.smooth.differentiable (by simp) x).hasFDerivAt.comp (v,x,(0:ℝ))
    (hasFDerivAt_id (𝕜:=ℝ) (v,x,(0:ℝ))).snd.fst
  exact Prod.ext ((DFunLike.congr_fun hd.fst.fderiv (0,j)).symm.trans hp)
    (DFunLike.congr_fun (hd.snd.unique hc) (0,j))

theorem inverse : Undo L.beam v (x,0) L.read := by
  apply Classical.epsilon_spec
  apply undo_exists (L.beam_near hB)
  let M := (fderiv ℝ L.beam (v,x,0)).comp (ContinuousLinearMap.inr ℝ (Vec d) (Lane d))
  have hinj : Function.Injective M := by
    apply (injective_iff_map_eq_zero M.toLinearMap).mpr
    rintro ⟨w,s⟩ hw
    change fderiv ℝ L.beam (v,x,0) (0,w,s) = 0 at hw
    rw [L.beam_df hB,Prod.mk_eq_zero] at hw
    have he := congr_arg (fderiv ℝ ρ x) hw.1
    rw [map_add,hw.2,zero_add,map_smul,smul_eq_mul,map_zero] at he
    have hz : s = 0 := (mul_eq_zero.mp he).resolve_right (L.start_unit hB).self_of_nhds.2.2.1
    exact Prod.ext (by simpa [hz] using hw.1) hz
  exact ⟨hinj,(LinearMap.injective_iff_surjective (f:=M.toLinearMap)).mp hinj⟩

end Lens

end Optics

end Rays

end RobustWave
