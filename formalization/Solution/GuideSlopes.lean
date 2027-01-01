module

public import Solution.GuideAccuracy
public import Solution.UniformPower
public import Solution.FrameRates

/-! Every chosen column has polynomially bounded derivatives after normalization, uniformly on a compact set. -/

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


variable {ι : Type*} {R : Scale ι} {δ : ℝ} {a₀ : ι → Setup d} {i₀ : ι → ColumnIndex d}
  {z₀ : ι → Site d} {K : Set (Site d)}

theorem range (w : Bool) (hq : ∀ᶠ j in R.l, G.Qualified δ (a₀ j))
    (hl : ∀ᶠ j in R.l, R.ρ j ≤ (a₀ j).k) (hk : Poly R (fun j ↦ (a₀ j).k)) :
    Waves.Range R (fun j ↦ G.shot w (i₀ j) (a₀ j)) := by
  have hr : Poly R (fun j ↦ ratio (i₀ j).1.2) :=
    Poly.bdd (C:=2) <| Eventually.of_forall fun j ↦ by rw [abs_of_pos (pos _)]; exact two _
  refine ⟨hq.mono fun j h ↦ G.valid (by linarith [h.high]) h.mass,hl,hk,
    hr.mul (hk.pow 24),δ+‖C.v‖,?_⟩
  filter_upwards [hq] with j hj
  exact (norm_le_norm_sub_add _ C.v).trans (add_le_add_left
    (by rw [←dist_eq_norm]; exact hj.near _ _) _)

def slope (a : Setup d) (i : ColumnIndex d) (z : Site d) :=
  max ‖fderiv ℝ (G.plainSample i a) z‖ ‖fderiv ℝ (G.wallSample i a) z‖

theorem slopes (ht : Packet.Thin R) (hK : IsCompact K)
    (hq : ∀ᶠ j in R.l, G.Qualified δ (a₀ j)) (hz : ∀ᶠ j in R.l, z₀ j ∈ K)
    (hl : ∀ j, (a₀ j).k = R.ρ j) :
    Poly R (fun j ↦ G.slope (a₀ j) (i₀ j) (z₀ j)) := by
  obtain ⟨z,_,htend⟩ := ht.compact hK hz
  let W : Weight R := ⟨fun _ ↦ 1,Eventually.of_forall fun _ ↦ one_pos⟩
  let Z : Track d (Vec d) W := ⟨z₀,z,htend⟩
  have he : ∀ᶠ j in R.l, R.ρ j ≤ (a₀ j).k := Eventually.of_forall fun j ↦ (hl j).ge
  have hk : Poly R (fun j ↦ (a₀ j).k) := (Poly.scale R).congr (Eventually.of_forall fun j ↦ (hl j).symm)
  have hp : Poly R (fun j ↦ ((a₀ j).k^24)⁻¹) := by
    apply Poly.bdd (C:=1)
    filter_upwards [hq] with j hj
    have hs : 1 ≤ (a₀ j).k := by linarith [hj.high]
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hs)
  have hu (w : Bool) : Poly R (fun j ↦ G.gain w (i₀ j) (a₀ j)) :=
    hk.mono (hq.mono fun j hj ↦ (hj.bound w _).trans (le_abs_self _))
  unfold slope
  apply Packet.poly_max
  · exact
      (U.full.poly (T:=Z) (L:=fun j ↦ ((a₀ j).k^24)⁻¹) (H:=fun j ↦ G.gain false (i₀ j) (a₀ j)) (F:=fun j ↦ (G.shot false (i₀ j) (a₀ j)).wave C.T)
       ((G.range (i₀:=i₀) false hq he hk).field C.T Z) hp (hu false))
  · exact (U.face.poly (T:=Z) (L:=fun j ↦ ((a₀ j).k^24)⁻¹) (H:=fun j ↦ G.gain true (i₀ j) (a₀ j)) (F:=fun j ↦ C.divided (G.shot true (i₀ j) (a₀ j)))
       ((C.divided_jets ht (G.range (i₀:=i₀) true hq he hk)).jets Z) hp (hu true))

end Guide
end Scene

end Rays

end RobustWave
