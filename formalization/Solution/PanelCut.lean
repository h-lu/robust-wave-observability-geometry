module

public import Solution.PanelChart

/-! Cut off at the band scale and extend to the whole physical manifold. -/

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
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]


def nearBall (a : Site d) (σ : ℝ) (z : Site d) := Packet.clip (σ • (z-a))

def wrap (p : X) (g : Site d → ℝ) (q : ℝ × X) :=
  if q.2 ∈ (chartAt (Vec d) p).source then g (coord p q) else 0

def post (a : Site d) (σ : ℝ) (g : Site d → ℝ) :=
  wrap C.p (nearBall a σ * g)

structure Fits (a : Site d) (σ : ℝ) : Prop where
  pos : 0 < σ
  radius : σ⁻¹ ≤ P.rad/2
  center : dist a C.o ≤ P.rad/2

variable {P}

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem Fits.mem (h : P.Fits a σ) (he : dist z a ≤ σ⁻¹) : z ∈ closedBall C.o P.rad :=
  mem_closedBall.mpr ((dist_triangle ..).trans (by linarith [h.radius,h.center]))

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem Fits.cut (h : P.Fits a σ) (he : σ⁻¹ < dist z a) :
    nearBall a σ z = 0 := by
  apply Packet.bump_out
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos h.pos,←dist_eq_norm,←div_le_iff₀' h.pos,one_div]
  exact he.le

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem Fits.inner (h : P.Fits a σ) (he : dist z a < σ⁻¹/2) :
    nearBall a σ =ᶠ[𝓝 z] 1 := by
  filter_upwards [isOpen_ball.eventually_mem (show z ∈ ball a (σ⁻¹/2) from he)] with y hy
  apply Packet.bump_in
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos h.pos,←dist_eq_norm,
    ←le_div_iff₀' h.pos,show 1/2/σ = σ⁻¹/2 by ring]
  exact (mem_ball.mp hy).le

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem post_patch (hp : q.2 ∈ (chartAt (Vec d) C.p).source) :
    post (C:=C) a σ g =ᶠ[𝓝 q] (nearBall a σ * g) ∘ coord C.p :=
  (patch hp).mono fun _ h ↦ ite_eq_left h

theorem Fits.off (h : P.Fits a σ) (hq : q ∉ P.outer) :
    post (C:=C) a σ g =ᶠ[𝓝 q] 0 := by
  filter_upwards [P.compact.isClosed.isOpen_compl.eventually_mem hq] with y hy
  simp only [post,wrap,Pi.mul_apply,Pi.zero_apply]
  split
  next hp =>
    have he : σ⁻¹ < dist (coord C.p y) a := lt_of_not_ge fun hl ↦ hy ⟨hp,h.mem hl⟩
    rw [h.cut he,zero_mul]
  rfl

theorem Fits.reg (h : P.Fits a σ) (hg : Sm g) : Reg d (post (C:=C) a σ g) := by
  intro q
  by_cases hq : q ∈ P.outer
  · have ht : Sm (nearBall a σ) := Packet.clip_reg.comp
      ((contDiff_const (c:=σ)).smul (contDiff_id.sub contDiff_const))
    exact (coord_regular_comp hq.1 (ht.mul hg).contDiffAt).congr_of_eventuallyEq (post_patch hq.1)
  exact (contMDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq (h.off hq)

end Panel
end Scene

end Rays

end RobustWave
