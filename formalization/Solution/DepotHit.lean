module

public import Solution.DepotMesh

/-! A mesh point furnishes all columns for the exact local interpolation theorem. -/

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


theorem mesh_hit (ht : U.Room p₀.μ) (hw : 4 ≤ w) (hm : m+1 ≤ w)
    (hq : U.Window D₀ p₀ m (bandNo j) q) :
    ∃ y ∈ U.mesh D₀ p₀ m w j,
      D₀.Hit U.P (U.setup p₀ w (bandNo j) y) (U.freq (bandNo j)) q ∧
      G.side p₀.l q ≤ exp 1*G.side p₀.l y := by
  have hj := bandNo_one j
  obtain ⟨y,hy,hd⟩ := (U.net D₀ p₀ m w hj).choose_spec.2.2 q hq
  have hh := U.mesh_window (D₀:=D₀) (p₀:=p₀) (m:=m) (w:=w) (j:=j) hy
  obtain ⟨ha,hb⟩ := hh.1.near_mesh ht hw hd
  refine ⟨y,hy,⟨hh.1.exposure ht hw,hq.1.outer,hd,hb,?_,?_⟩,hh.1.reverse ht hw hq.1.outer hd⟩
  · intro hf
    exact hh.1.height.trans (hh.2.1 hf)
  intro hf
  refine ⟨(neg_nonpos.mpr (inv_pos.mpr (p₀.width_pos hj w)).le).trans hq.1.side,?_⟩
  change U.P.K*(|q.1-y.1|+(p₀.width w (bandNo j))⁻¹) < U.C.H (U.atChart y).2
  rw [hh.1.height]
  have he : |q.1-y.1| ≤ (p₀.width w (bandNo j))⁻¹ := by
    rw [←Real.dist_eq]
    rw [Prod.dist_eq] at ha
    exact (le_max_left ..).trans ha
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith :
    |q.1-y.1|+(p₀.width w (bandNo j))⁻¹ ≤ 2*(p₀.width w (bandNo j))⁻¹) U.P.scale.le)
    ((ht.bulk_limit hj hm).trans_le (hh.2.2 hf))

theorem chart_bound (hq : q ∈ U.P.outer) (D₀ : Mode d n) :
    ‖D₀.down U.P (U.atChart q)‖ ≤
      sSup ((fun z ↦ ‖D₀.down U.P z‖) '' closedBall U.C.o U.P.rad) := by
  have hh := (isCompact_closedBall U.C.o U.P.rad).image (D₀.down_reg U.P).continuous.norm
  exact le_csSup hh.bddAbove (mem_image_of_mem _ hq.2)


end Depot

end Rays

end RobustWave
