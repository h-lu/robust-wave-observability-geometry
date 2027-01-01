module

public import Solution.RayCoordinates

/-! Orthogonality and unit speed in ray coordinates, including the launch hypersurface. -/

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


theorem seed_near :
    ∀ᶠ a in 𝓝 (v,x), ∀ c : Phase d, fderiv ℝ (kinetic B p) (seed B p x ρ σ a)
      (fderiv ℝ (seed B p x ρ σ) a c) = 0 := by
  filter_upwards [(L.start_unit hB).eventually_nhds,
    continuousAt_snd.eventually ((chartAt _ _).open_target.eventually_mem L.ok.center)] with a ha hc
  intro c
  have h₁ := (kinetic_reg (a:=seed B p x ρ σ a) hB hc).differentiableAt (by simp)
  have h₂ := ha.self_of_nhds.1.differentiableAt (by simp)
  have he : kinetic B p ∘ seed B p x ρ σ =ᶠ[𝓝 a] fun _ ↦ 1/2 := ha.mono fun _ h ↦ h.2.1
  have hd := (h₁.hasFDerivAt.comp a h₂.hasFDerivAt).congr_of_eventuallyEq he.symm
  exact DFunLike.congr_fun (hd.unique (hasFDerivAt_const (1/2:ℝ) a)) c

theorem unit :
    ∀ᶠ b in 𝓝 (v,x,(0:ℝ)), gForm B p (L.pos b) (L.speed b) (L.speed b)=1 := by
  have ht : Tendsto (fun a : BundleRay d ↦ (a.1,a.2.1)) (𝓝 (v,x,(0:ℝ))) (𝓝 (v,x)) :=
    continuousAt_fst.prodMk_nhds continuousAt_snd.fst
  filter_upwards [ht.eventually (L.start_unit hB),
    (L.emit_near hB).self_of_nhds.continuousAt.eventually (L.A.conserve hB)] with b ha hb
  exact (div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp (hb.trans ha.2.1)

theorem pairing :
    ∀ᶠ b in 𝓝 (v,x,(0:ℝ)), ∀ j : Lane d, fderiv ℝ ρ b.2.1 j.1 = 0 →
      gForm B p (L.pos b) (L.speed b) (fderiv ℝ L.pos b (0,j)) =
        label B p x b.1 j.1 + j.2 := by
  have ht : Tendsto (fun a : BundleRay d ↦ (a.1,a.2.1)) (𝓝 (v,x,(0:ℝ))) (𝓝 (v,x)) :=
    continuousAt_fst.prodMk_nhds continuousAt_snd.fst
  filter_upwards [ht.eventually (L.start_unit hB),ht.eventually (L.seed_near hB),
    (L.emit_near hB).self_of_nhds.continuousAt.eventually (L.A.variation hB),
    L.unit hB,L.pos_df hB] with b ha hd hv hu hp
  intro j hj
  let c : Phase d := (0,j.1)
  have he := hv _ (hd c)
  change gForm B p (L.pos b) (L.speed b)
      (fderiv ℝ L.A.pos (L.emit b) (fderiv ℝ (seed B p x ρ σ) (b.1,b.2.1) c,0)) =
    gForm B p b.2.1 (start B p x ρ σ (b.1,b.2.1))
      (fderiv ℝ (seed B p x ρ σ) (b.1,b.2.1) c).1 at he
  rw [seed_fst ha.1,ha.2.2.2 _ hj] at he
  rw [hp c j.2,map_add,map_smul,smul_eq_mul,hu,mul_one,he]

theorem read_zero : L.read (v,x,0) = (x,0) := by
  simpa only [L.beam_zero] using (L.inverse hB).eq

theorem right : ∀ᶠ a in 𝓝 (v,x,(0:ℝ)),
    SmAt L.read a ∧ L.beam (a.1,L.read a) = a.2 := by
  simpa only [L.beam_zero] using (L.inverse hB).right

theorem slice :
    ∀ᶠ a in 𝓝 (v,x), ρ a.2 = 0 → L.read (a.1,a.2,0) = (a.2,0) := by
  have ht : Tendsto (fun a : Phase d ↦ (a.1,a.2,(0:ℝ))) (𝓝 (v,x)) (𝓝 (v,x,(0:ℝ))) :=
    continuousAt_fst.prodMk_nhds (continuousAt_snd.prodMk_nhds continuousAt_const)
  filter_upwards [ht.eventually (L.inverse hB).left] with a ha
  intro h
  simpa only [beam,Function.comp_apply,L.pos_zero,h] using ha.2

end Lens

end Optics

end Rays

end RobustWave
