module

public import Solution.HeightProjection
public import Solution.GuideMesh

/-! Wall coordinates and a retraction estimate in a spacetime chart. Time is unchanged at every projection. -/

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
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


structure WallMap where
  down : Site d → Site (d-1)
  up : Site (d-1) → Site d
  reg_down : Sm down
  reg_up : Sm up
  M : ℝ
  pos : 0 < M
  near : ∀ᶠ z in 𝓝 C.o, |fixed C.H z| ≤ M⁻¹ →
    C.wall ∧ fixed C.H (up (down z)) = 0 ∧ dist (up (down z)) z ≤ M * |fixed C.H z|

theorem wallMap : Nonempty C.WallMap := by
  by_cases hw : C.wall
  · have hz : C.H C.o.2 = 0 :=
      (C.profile.eval).trans (C.factor.on _ (C.edge hw).1.wall)
    obtain ⟨J⟩ := Divide.straight C.profile.reg hz (C.profile.unit hB C.factor hz)
    obtain ⟨u,v,M,hu,hv,hm,he⟩ := J.projection
    refine ⟨⟨fun z ↦ (z.1,u z.2),fun z ↦ (z.1,v z.2),
      contDiff_fst.prodMk (hu.comp contDiff_snd),contDiff_fst.prodMk (hv.comp contDiff_snd),
      M,hm,?_⟩⟩
    filter_upwards [continuousAt_snd.eventually he] with z hz _
    refine ⟨hw,hz.1,?_⟩
    rw [Prod.dist_eq]; dsimp only
    rw [dist_self,max_eq_right dist_nonneg]
    exact hz.2
  have hh := C.away hw
  let M := (C.H C.o.2/2)⁻¹
  have hl : M⁻¹ < fixed C.H C.o := by rw [show M⁻¹ = _ from inv_inv (C.H C.o.2/2),fixed]; linarith
  refine ⟨⟨fun _ ↦ 0,fun _ ↦ 0,contDiff_const,contDiff_const,M,by unfold M; positivity,?_⟩⟩
  filter_upwards [C.fixed_reg.continuous.continuousAt.eventually (lt_mem_nhds hl)] with z hz he
  exact (hz.not_ge ((le_abs_self _).trans he)).elim

omit hB [IsManifold (Iₑ d) ∞ X] in
theorem WallMap.at_level {C : Scene B r f A} (V : C.WallMap)
    {z : Site d} (hz : fixed C.H z = 0) (h : |fixed C.H z| ≤ V.M⁻¹ →
      C.wall ∧ fixed C.H (V.up (V.down z)) = 0 ∧ dist (V.up (V.down z)) z ≤ V.M * |fixed C.H z|) :
    C.wall ∧ V.up (V.down z) = z := by
  have he := h (by rw [hz,abs_zero]; exact (inv_pos.mpr V.pos).le)
  refine ⟨he.1,dist_le_zero.mp ?_⟩
  simpa only [hz,abs_zero,mul_zero] using he.2.2

end Scene

end Rays

end RobustWave
