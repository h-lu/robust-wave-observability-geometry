module

public import Solution.LocalBox

/-! Extend the optical coordinates to smooth data on the entire ambient space for the transport profiles. -/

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
open Waves Layer
variable {L : Lens B p x v ρ σ} {T : Tube d} {P : Operator d}
    {V : Knobs × Site d → ℝ} {b : BundleRay d} {j : Lane d}


structure Fit (L : Lens B p x v ρ σ) (T : Tube d) : Prop where
  read : ∀ᶠ a in 𝓝 (v,x), ∀ t : ℝ,
    T.back (a.1,t,a.2) = (t-(L.root a).2,(L.root a).1) ∧
    T.span (a.1,t,a.2) = (L.root a).2 ∧ T.phase (a.1,t,a.2) = L.spatial a - t
  walk : ∀ᶠ b in 𝓝 (v,x,(0:ℝ)), ∀ t : ℝ,
    T.flow ((b.1,t,b.2.1),b.2.2) = (t+b.2.2,L.pos b)

theorem Lens.fit [IsManifold (Iₑ d) ∞ X] (L : Lens B p x v ρ σ) (hB : Admissible B)
    (P : Operator d) (hV : Sm V) :
    ∃ T : Tube d, T.op = P ∧ T.pot = V ∧ Fit L T := by
  obtain ⟨R,hR,hR'⟩ := extend_germ (f:=L.root) ((L.root_near hB).mono fun _ h ↦ h.1)
  obtain ⟨S,hS,hS'⟩ := extend_germ (f:=L.spatial) ((L.regular hB).mono fun _ h ↦ h.1)
  obtain ⟨F,hF,hF'⟩ := extend_germ (f:=L.pos) ((L.beam_near hB).mono fun _ h ↦ h.fst)
  have hh : Sm (fun a : Base d ↦ R (a.1,a.2.2)) :=
    hR.comp (contDiff_fst.prodMk contDiff_snd.snd)
  let T : Tube d := {
    op := P
    phase := fun a ↦ S (a.1,a.2.2) - a.2.1
    back := fun a ↦ (a.2.1-(R (a.1,a.2.2)).2,(R (a.1,a.2.2)).1)
    span := fun a ↦ (R (a.1,a.2.2)).2
    flow := fun b ↦ (b.1.2.1+b.2,F (b.1.1,b.1.2.2,b.2))
    pot := V
    phase_reg := (hS.comp (contDiff_fst.prodMk contDiff_snd.snd)).sub contDiff_snd.fst
    back_reg := (contDiff_snd.fst.sub hh.snd).prodMk hh.fst
    span_reg := hh.snd
    flow_reg := (contDiff_fst.snd.fst.add contDiff_snd).prodMk
      (hF.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.snd.prodMk contDiff_snd)))
    pot_reg := hV }
  refine ⟨T,rfl,rfl,?_,?_⟩
  · filter_upwards [hR',hS'] with a ha h t
    simp only [T,Prod.mk.eta,ha,h,and_self]
  · filter_upwards [hF'] with b hb t
    simp only [T,Prod.mk.eta,hb]
end Optics

end Rays

end RobustWave
