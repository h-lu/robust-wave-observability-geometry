module

public import Solution.GuideBudget

/-! Uniform estimates on all columns of a pencil, for both the quotient and a single traveling wave. -/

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
open Select (Pencil RayIndex ToneIndex ColumnIndex)
namespace Guide
variable {C U} (G : C.Guide U) {k m : ℝ} {i : ColumnIndex d} {j : RayIndex d} {w₀ : Bool}




def gain (w : Bool) (i : ColumnIndex d) (a : Setup d) :=
  unitCost C U w a.z (G.shot w i a)

def plainSample (i : ColumnIndex d) (a : Setup d) (y : Site d) :=
  U.full.sample (a.k^24)⁻¹ (G.gain false i a) ((G.shot false i a).wave C.T) y

def wallSample (i : ColumnIndex d) (a : Setup d) (y : Site d) :=
  U.face.sample (a.k^24)⁻¹ (G.gain true i a) (C.divided (G.shot true i a)) y

structure Qualified (δ : ℝ) (a : Setup d) : Prop where
  high : 2 ≤ a.k
  mass : |a.m| ≤ a.k
  price : Select.Screen.charge d (aperture a.k) ≤ a.k^9
  accurate : Select.Screen.charge d (aperture a.k) * (2*(a.k^10)⁻¹) ≤ 1/104
  near : ∀ w i, dist (G.shot w i a).ξ C.v ≤ δ
  bound : ∀ w i, |G.gain w i a| ≤ a.k
  aimed : ∀ w i, 0 ≤ C.H a.z.2 → C.Aimed (G.shot w i a) a.z
  direct : ∀ i, ‖G.plainSample i a a.z -
    Select.Screen.trim LinearIsometry.id (Select.Screen.model (G.pencil a.z a.k) i)‖ ≤ (a.k^10)⁻¹
  trace : fixed C.H a.z = 0 → ∀ i, ‖G.wallSample i a a.z -
    Select.Screen.trim U.axis.axes (Select.Screen.model (G.pencil a.z a.k) i)‖ ≤ (a.k^10)⁻¹

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem trace_limit : ∀ᶠ a in near C, fixed C.H a.z = 0 → ∀ i,
    ‖G.wallSample i a a.z -
      Select.Screen.trim U.axis.axes (Select.Screen.model (G.pencil a.z a.k) i)‖ ≤ (a.k^10)⁻¹ := by
  by_cases hw : C.wall
  · change ∀ᶠ a in near C, a ∈ {a : Setup d | fixed C.H a.z = 0} → _
    apply eventually_inf_principal.mp
    exact eventually_all.mpr fun i ↦ accurate edge_le (G.wall_error hB hw i)
  filter_upwards [(tend C).snd_nhds.eventually
    (C.profile.reg.continuous.continuousAt.eventually_ne (C.away hw).ne')] with a ha he
  exact (ha he).elim

theorem qualified {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℝ, 2 ≤ N ∧ ∀ᶠ z in 𝓝 C.o, ∀ k m, N ≤ k → N * |m| ≤ k →
      G.Qualified δ ⟨z,k,m⟩ := by
  apply unpack C
  have hn : ∀ᶠ a in near C, ∀ w i, dist (G.shot w i a).ξ C.v ≤ δ :=
    eventually_all.mpr fun w ↦ eventually_all.mpr fun i ↦
      (G.paired hB w i).fst_nhds.eventually (closedBall_mem_nhds _ hδ)
  have hg : ∀ᶠ a in near C, ∀ w i, |G.gain w i a| ≤ a.k :=
    eventually_all.mpr fun w ↦ eventually_all.mpr fun i ↦ G.bounded hB w i
  have ha : ∀ᶠ a in near C, ∀ w i, 0 ≤ C.H a.z.2 → C.Aimed (G.shot w i a) a.z :=
    eventually_all.mpr fun w ↦ eventually_all.mpr fun i ↦ G.direction hB w i
  have hp : ∀ᶠ a in near C, ∀ i, ‖G.plainSample i a a.z -
      Select.Screen.trim LinearIsometry.id (Select.Screen.model (G.pencil a.z a.k) i)‖ ≤
      (a.k^10)⁻¹ := eventually_all.mpr fun i ↦ accurate le_rfl (G.direct_error hB i)
  filter_upwards [admissible C,(large C).eventually (affordable d),hn,hg,ha,hp,G.trace_limit hB]
    with a hd hb hn hg ha hp ht
  exact ⟨hd.1,hd.2,hb.1,hb.2,hn,hg,ha,hp,ht⟩

end Guide
end Scene

end Rays

end RobustWave
