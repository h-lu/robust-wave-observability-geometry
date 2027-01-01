module

public import Solution.ParameterInverse

/-! The smooth forward family of rays with a varying incidence parameter. -/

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

abbrev Lane (d : ℕ) := Vec d × ℝ
abbrev BundleRay (d : ℕ) := Vec d × Lane d

def seed (B : Body d X) (p : X) (x : Vec d) (ρ : Vec d → ℝ) (σ : ℝ) (a : Phase d) :
    Phase d := (a.2,start B p x ρ σ a)

structure Lens (B : Body d X) (p : X) (x v : Vec d) (ρ : Vec d → ℝ) (σ : ℝ) where
  ok : Launch B p x v ρ
  sign : σ^2=1
  A : Stream B p (seed B p x ρ σ (v,x))

theorem Launch.lens [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
    (h : Launch B p x v ρ) (hs : σ^2=1) :
    Nonempty (Lens B p x v ρ σ) := by
  obtain ⟨A⟩ := stream hB (a₀:=seed B p x ρ σ (v,x)) h.center
  exact ⟨⟨h,hs,A⟩⟩

namespace Lens

variable (L : Lens B p x v ρ σ)

def emit (_L : Lens B p x v ρ σ) (a : BundleRay d) : View d := (seed B p x ρ σ (a.1,a.2.1),a.2.2)
def pos (a : BundleRay d) := L.A.pos (L.emit a)
def speed (a : BundleRay d) := L.A.vel (L.emit a)
def beam (a : BundleRay d) : Lane d := (L.pos a,ρ a.2.1)
def read := Classical.epsilon (Undo L.beam v (x,0))

@[simp] theorem pos_zero (ξ y : Vec d) : L.pos (ξ,y,0) = y := by
  exact L.A.pos_zero (seed B p x ρ σ (ξ,y))

@[simp] theorem speed_zero (ξ y : Vec d) : L.speed (ξ,y,0) = start B p x ρ σ (ξ,y) := by
  exact L.A.vel_zero (seed B p x ρ σ (ξ,y))

@[simp] theorem beam_zero (ξ : Vec d) : L.beam (ξ,x,0) = (x,0) := by
  simp [beam,L.ok.zero]

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include L hB

theorem start_unit :
    ∀ᶠ a in 𝓝 (v,x), SmAt (seed B p x ρ σ) a ∧
      kinetic B p (seed B p x ρ σ a) = 1/2 ∧
      fderiv ℝ ρ a.2 (start B p x ρ σ a) ≠ 0 ∧
      ∀ u, fderiv ℝ ρ a.2 u = 0 → gForm B p a.2 (start B p x ρ σ a) u = label B p x a.1 u := by
  filter_upwards [L.ok.data hB σ] with a ha
  obtain ⟨hs,hx,hr,h⟩ := ha
  have hs' := L.sign
  have hn : σ ≠ 0 := by intro h'; simp [h'] at hs'
  refine ⟨contDiffAt_snd.prodMk hs,?_,?_,fun _ hu ↦ tangent B hx hu _ _⟩
  · simp only [kinetic,seed,start,unit B hx hr h L.sign]
  unfold start
  rw [incidence B hx hr]
  exact mul_ne_zero (normalScale_pos B hx hr).ne'
    (mul_ne_zero hn (Real.sqrt_pos.mpr h).ne')

theorem emit_near :
    ∀ᶠ a in 𝓝 (v,x,(0:ℝ)), SmAt L.emit a := by
  have ht : Tendsto (fun a : BundleRay d ↦ (a.1,a.2.1)) (𝓝 (v,x,(0:ℝ))) (𝓝 (v,x)) :=
    continuousAt_fst.prodMk_nhds continuousAt_snd.fst
  filter_upwards [ht.eventually (L.start_unit hB)] with a ha
  exact (ha.1.comp a (f:=fun a : BundleRay d ↦ (a.1,a.2.1))
    (contDiffAt_fst.prodMk contDiffAt_snd.fst)).prodMk contDiffAt_snd.snd

theorem beam_near : ∀ᶠ a in 𝓝 (v,x,(0:ℝ)), SmAt L.beam a := by
  filter_upwards [L.emit_near hB] with a ha
  exact (L.A.pos_reg.contDiffAt.comp a ha).prodMk
    (L.ok.smooth.contDiffAt.comp a (f:=fun a : BundleRay d ↦ a.2.1) contDiffAt_snd.fst)

end Lens

end Optics

end Rays

end RobustWave
