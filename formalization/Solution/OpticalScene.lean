module

public import Solution.LaunchPoint

/-! A local pair of real waves, its divided field, and their all-order estimates before clipping. -/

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
open Divide Optics Waves Lorentz.Repair
open scoped Classical
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {r : X → ℝ} {f : ℝ × X → ℝ} {A : MassLaw d X}
  {a b z : Site d} {ξ : Vec d} {u₀ : ℝ × X} {D : Beam d}


structure Scene (B : Body d X) (r : X → ℝ) (f : ℝ × X → ℝ) (A : MassLaw d X)
    extends Point B r f where
  σ : ℝ
  sign : Direct B p o.2 v ρ σ
  L : Lens B p o.2 v ρ σ
  M : Lens B p o.2 v ρ (-σ)
  T : Tube d
  S : Tube d
  forward : Ready L T A o.1
  reverse : Ready M S A o.1
  method : Method (fixed H) o

theorem scene_exists [IsManifold (Iₑ d) ∞ X] (hB : Admissible B) (P : Point B r f)
    (A : MassLaw d X) : ∃ C : Scene B r f A, C.toPoint = P := by
  obtain ⟨σ,hσ,hd⟩ := P.launch.sign
  obtain ⟨L⟩ := P.launch.lens hB hσ
  obtain ⟨M⟩ := P.launch.lens hB (show (-σ)^2 = 1 by rw [neg_sq,hσ])
  obtain ⟨T,hT⟩ := L.ready hB A P.o.1
  obtain ⟨S,hS⟩ := M.ready hB A P.o.1
  obtain ⟨J⟩ := (P.profile.regular hB P.factor P.o.1).method (P.profile.reg.comp contDiff_snd)
  exact ⟨⟨P,σ,hd,L,M,T,S,hT,hS,J⟩,rfl⟩

namespace Scene
variable (C : Scene B r f A)

def raw (D : Beam d) :=
  if C.wall then D.wave C.T - D.wave C.S else D.wave C.T
def divided (D : Beam d) := C.method.apply (C.raw D)

theorem raw_reg (D : Beam d) : Sm (C.raw D) := by
  unfold raw
  split
  · exact (D.wave_reg _).sub (D.wave_reg _)
  exact D.wave_reg _

theorem divided_reg (D : Beam d) : Sm (C.divided D) := C.method.reg (C.raw_reg D)

variable {ι : Type*} {R : Scale ι} {W : Weight R} {Q : ι → Beam d}

theorem raw_jets (hQ : Waves.Range R Q) :
    Moderate W (fun i ↦ C.raw (Q i)) := by
  by_cases hw : C.wall
  · simpa only [raw,ite_eq_left hw] using!
      (Moderate.beam (W:=W) hQ C.T).sub (Moderate.beam hQ C.S)
  simpa only [raw,ite_eq_right hw] using Moderate.beam (W:=W) hQ C.T

theorem divided_jets (ht : Packet.Thin R) (hQ : Waves.Range R Q) :
    Moderate W (fun i ↦ C.divided (Q i)) :=
  (C.raw_jets (W:=W) hQ).divide ht C.method

end Scene

end Rays

end RobustWave
