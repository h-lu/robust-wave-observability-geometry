module

public import Solution.WallFrequency

/-! Matching the actual incident symbol and tangential reflected symbol with the two-frequency model. -/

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

namespace Scene
variable (C : Scene B r f A)
open Measurement
variable (U : Ortho.Basis B C.p C.o.2 C.ρ)
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


def incidentSymbol (a : Base d) :=
  ∀ w : Site d, Layer.δ w (C.T.phi a.1) a.2 = gForm B C.p a.2.2 (C.L.velocity (a.1,a.2.2)) w.2 - w.1

theorem symbol_near :
    ∀ᶠ a in 𝓝 (C.v,C.o), C.incidentSymbol a := by
  have ht : Tendsto (fun a : Base d ↦ (a.1,a.2.2)) (𝓝 (C.v,C.o)) (𝓝 (C.v,C.o.2)) :=
    continuousAt_fst.prodMk_nhds continuousAt_snd.snd
  exact (ht.eventually (C.forward.toFit.symbol hB)).mono fun a h ↦ h a.2.1

omit hB [IsManifold (Iₑ d) ∞ X] in
theorem direct_lock {n : ℕ} (E : Vec n →ₗᵢ[ℝ] Vec d) {w : List (Field d)} {s₀ : Bool}
    (hc : U.aligned z) (hs : C.incidentSymbol (D.ξ,z)) (hv : C.L.velocity (D.ξ,z.2) = U.F z.2 v)
    (hq : D.freq * C.T.phi D.ξ z + D.shift + w.length*(Real.pi/2) = Measurement.angle s₀) :
    Locked (U.measure E) E C.T s₀ (-1,v) D w z := by
  refine ⟨hq,fun i ↦ ?_⟩
  let y := Select.Screen.up E (basisST i)
  change Layer.δ (U.push y z) (C.T.phi D.ξ) z = Select.pairing (-1,v) y
  have he := hs (U.push y z)
  change _ = gForm B C.p z.2 (C.L.velocity (D.ξ,z.2)) (U.F z.2 y.2) - y.1 at he
  exact he.trans (by rw [hv,hc.2.1,Select.pairing]; dsimp only; ring)

theorem same_face (hw : C.wall) :
    ∀ᶠ a in 𝓝 (C.v,C.o), fixed C.H a.2 = 0 → ∀ i,
      Layer.δ (U.face.vec i a.2) (C.S.phi a.1) a.2 =
        Layer.δ (U.face.vec i a.2) (C.T.phi a.1) a.2 := by
  filter_upwards [(C.twin hB hw).eventually_nhds,
    continuousAt_snd.eventually (C.tangent U hB hw)] with a ht hu hz i
  apply Measurement.Frame.Along.deriv _ C.fixed_reg (C.S.phi_reg _) (C.T.phi_reg _) hu.1 hz
    (U.face.vec i) (hu.2 hz i)
  have hm : Tendsto (fun y ↦ (a.1,y)) (𝓝 a.2) (𝓝 a) := tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (hm.eventually ht).mono fun _ h he ↦ (h he).phase

omit hB [IsManifold (Iₑ d) ∞ X] in
theorem transfer {w : List (Field d)} {s₀ : Bool}
    (ht : C.Twin (D.ξ,z))
    (he : ∀ i, Layer.δ (U.face.vec i z) (C.S.phi D.ξ) z =
      Layer.δ (U.face.vec i z) (C.T.phi D.ξ) z)
    (hd : Locked U.face U.axis.axes C.T s₀ a D w z) :
    Locked U.face U.axis.axes C.S s₀ a D w z :=
  ⟨by rw [show C.S.phi D.ξ z = C.T.phi D.ξ z from ht.phase]; exact hd.angle,
   fun i ↦ (he i).trans (hd.phase i)⟩

end Scene

end Rays

end RobustWave
