module

public import Solution.BeamPanel
public import Solution.ClipJets

/-! The compact image of a closed ball and the open physical patch in which its center can move. -/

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
open Select (ColumnIndex)
namespace Panel
variable {C} (P : C.Panel) {k m σ τ : ℝ} {i : ColumnIndex d} {w₀ : Bool}
  {g h : Site d → ℝ} {q : ℝ × X} {a₀ : Guide.Setup d}


def patchAt (q : ℝ × X) := q.2 ∈ (chartAt (Vec d) C.p).source ∧
  coord C.p q ∈ closedBall C.o P.rad

def outer : Set (ℝ × X) := {q | P.patchAt q}
def inner : Set (ℝ × X) := {q | q.2 ∈ (chartAt (Vec d) C.p).source ∧
  dist (coord C.p q) C.o < P.rad/4}

theorem target (hz : z ∈ closedBall C.o P.rad) :
    z.2 ∈ (chartAt (Vec d) C.p).target := (P.smooth z hz).profile.target

theorem decoded (hz : z ∈ closedBall C.o P.rad) : decode C.p z ∈ P.outer :=
  ⟨(chartAt _ _).map_target (P.target hz),by rwa [coord_decode (P.target hz)]⟩

theorem outer_eq : P.outer = decode C.p '' closedBall C.o P.rad := by
  ext q
  constructor
  · intro h
    exact ⟨_,h.2,decode_coord h.1⟩
  rintro ⟨z,hz,rfl⟩
  exact P.decoded hz

theorem inner_outer : P.inner ⊆ P.outer := by
  intro q h
  exact ⟨h.1,mem_closedBall.mpr (by linarith [h.2,P.radius])⟩

theorem central (hq : q.2 ∈ (chartAt (Vec d) C.p).source) (he : coord C.p q = C.o) :
    q ∈ P.inner := ⟨hq,by rw [he,dist_self]; linarith [P.radius]⟩

theorem factor_eq (hq : q ∈ P.outer) :
    C.H (coord C.p q).2 = r q.2 := by
  rw [(P.smooth _ hq.2).profile.eval]
  exact congrArg r ((chartAt _ _).left_inv hq.1)

theorem face_eq (hq : q ∈ P.outer) : C.F (coord C.p q) = f q :=
  (P.smooth _ hq.2).face.eq_of_nhds.trans (congrArg f (decode_coord hq.1))

variable [IsManifold (Iₑ d) ∞ X]

theorem compact : IsCompact P.outer := by
  rw [P.outer_eq]
  exact (isCompact_closedBall ..).image_of_continuousOn fun z hz ↦
    (decode_regular (z:=z) (P.target hz)).continuousAt.continuousWithinAt

theorem interior : IsOpen P.inner := by
  apply isOpen_iff_mem_nhds.mpr
  intro q h
  exact (patch h.1).and ((coord_regular (z:=q) h.1).continuousAt.eventually
    (isOpen_ball.eventually_mem (show coord C.p q ∈ ball C.o (P.rad/4) from h.2)))

end Panel
end Scene

end Rays

end RobustWave
