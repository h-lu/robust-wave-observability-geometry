module

public import Solution.DepotLive

/-! Finite meshes of centers on the wall or separated from it. The centers themselves satisfy all the face and height constraints. -/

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

open Real Lorentz.Repair
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {b l a μ k σ : ℝ} {j : ℕ} {q : ℝ × X} {g : ℝ × X → ℝ}
  {E : Set (ℝ × X)} {o : X} {stat : Prop} {G : Front B b E o stat}
variable {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d X W}
  {D L M N : ι → ℝ} {c : Bool} {e : ℤ}
open Divide Optics Waves
open scoped Classical
open Select (ColumnIndex)
variable {r : X → ℝ} {A : MassLaw d X} {f : ℝ × X → ℝ}
  {z z₁ z₂ : Site d} {n m w : ℕ} {J₀ : ℝ} {p₀ : Fuel} {q₀ q₁ : ℝ × X}

namespace Depot
variable (U : Depot G r A) {D₀ : Mode d n} {j' : ℕ} {ν K τ : ℝ}


open Module

def Window (D₀ : Mode d n) (p₀ : Fuel) (m : ℕ) (J₀ : ℝ) (q : ℝ × X) :=
  U.Center J₀ q ∧ (D₀.flag → r q.2 = 0) ∧ (¬ D₀.flag → (p₀.width m J₀)⁻¹ ≤ r q.2)

def boundRad := 1 + ‖U.C.o‖ + U.P.rad
def spacing (p₀ : Fuel) (w : ℕ) (J₀ : ℝ) := ((p₀.width w J₀)^U.P.n)⁻¹
def count (p₀ : Fuel) (w : ℕ) (J₀ : ℝ) :=
  (3*U.boundRad*((p₀.width w J₀)^U.P.n))^finrank ℝ (Site d)

theorem bounded (hq : q ∈ U.P.outer) : ‖U.atChart q‖ ≤ U.boundRad := by
  have hh := dist_triangle (U.atChart q) U.C.o 0
  rw [dist_zero_right,dist_zero_right] at hh
  have hd : dist (U.atChart q) U.C.o ≤ U.P.rad := hq.2
  unfold boundRad
  linarith

theorem net (D₀ : Mode d n) (p₀ : Fuel) (m w : ℕ) (hj : 1 ≤ J₀) :
    ∃ s : Finset (ℝ × X), (s.card:ℝ) ≤ U.count p₀ w J₀ ∧
      (∀ q ∈ s, U.Window D₀ p₀ m J₀ q) ∧
      ∀ q, U.Window D₀ p₀ m J₀ q →
        ∃ y ∈ s, dist (U.atChart q) (U.atChart y) ≤ U.spacing p₀ w J₀ := by
  let S := U.atChart '' {q | U.Window D₀ p₀ m J₀ q}
  have hs : S ⊆ closedBall 0 U.boundRad := by
    rintro _ ⟨q,hq,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact U.bounded hq.1.outer
  have hp : 0 < U.spacing p₀ w J₀ := inv_pos.mpr (pow_pos (p₀.width_pos hj w) _)
  have hh : U.spacing p₀ w J₀ ≤ U.boundRad := by
    have hs₁ : 1 ≤ p₀.width w J₀ := one_le_pow₀ (p₀.scale_one hj)
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ hs₁)).trans
      (by unfold boundRad; linarith [norm_nonneg U.C.o,U.P.radius])
  obtain ⟨A,⟨ha,_,hb⟩,hc⟩ := Select.mesh hs hp hh
  refine ⟨A.image U.fromChart,?_,?_,?_⟩
  · have he : ((A.image U.fromChart).card:ℝ) ≤ (A.card:ℝ) := by exact_mod_cast Finset.card_image_le
    apply he.trans
    simpa only [count,spacing,div_inv_eq_mul] using hc
  · intro q hq
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨y,hy,rfl⟩ := ha hz
    rwa [fromChart,atChart,decode_coord hy.1.outer.1]
  intro q hq
  obtain ⟨z,hz,hd⟩ := hb _ (mem_image_of_mem _ hq)
  refine ⟨U.fromChart z,Finset.mem_image_of_mem _ hz,?_⟩
  obtain ⟨y,hy,rfl⟩ := ha hz
  rwa [show U.fromChart (U.atChart y) = y from decode_coord hy.1.outer.1]

def mesh (D₀ : Mode d n) (p₀ : Fuel) (m w j : ℕ) :=
  (U.net D₀ p₀ m w (bandNo_one j)).choose

theorem mesh_count (D₀ : Mode d n) (p₀ : Fuel) (m w j : ℕ) :
    ((U.mesh D₀ p₀ m w j).card:ℝ) ≤ U.count p₀ w (bandNo j) :=
  (U.net D₀ p₀ m w (bandNo_one j)).choose_spec.1

theorem mesh_window (hq : q ∈ U.mesh D₀ p₀ m w j) :
    U.Window D₀ p₀ m (bandNo j) q :=
  (U.net D₀ p₀ m w (bandNo_one j)).choose_spec.2.1 q hq


end Depot

end Rays

end RobustWave
