module

public import Solution.ChartPrincipal

/-! In any fixed chart, identification with the exact manifold bilinear form and wave operator. -/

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

namespace Waves
open Layer Lorentz.Repair
variable {z : Site d} {a b : ℝ × X → ℝ} {f g : Site d → ℝ} {P : Operator d} {T : Tube d}
    {r : ℝ × X} {ξ : Vec d}


omit [MeasurableSpace X] in
theorem read_direction (a : ℝ × X → ℝ) (hz : z.2 ∈ (chartAt (Vec d) p).target) (u : Site d) :
    localField p (dir p u a) =ᶠ[𝓝 z] δ u (localField p a) := by
  filter_upwards [target_near hz] with x hx
  change fderiv ℝ (localField p a) (coord p (decode p x)) u = _
  rw [coord_decode hx]
  rfl

omit [MeasurableSpace X] in
theorem read_second (a : ℝ × X → ℝ) (hr : r.2 ∈ (chartAt (Vec d) p).source) (u v : Site d) :
    dir p u (dir p v a) r = δ u (δ v (localField p a)) (coord p r) :=
  DFunLike.congr_fun (read_direction a (z:=coord p r)
    ((chartAt _ _).map_source hr) v).fderiv_eq _

variable [IsManifold (Iₑ d) ∞ X] [T2Space X]
omit [MeasurableSpace X] in
theorem read_time (ha : Local (d:=d) a r) (hr : r.2 ∈ (chartAt (Vec d) p).source) :
    dt (dt a) r = δ (1,0) (δ (1,0) (localField p a)) (coord (d:=d) p r) := by
  have hh : dt a =ᶠ[𝓝 r] dir p ((1,0) : Site d) a := by
    filter_upwards [ha.eventually_nhds,patch hr] with y hy h
    exact Local.temporal hy h
  rw [(dt_germ hh).eq_of_nhds,(ha.dir hr _).temporal hr,read_second a hr]

theorem Matches.wave (h : Matches P B p (coord p r)) (hB : Admissible B)
    (ha : Local (d:=d) a r) (hr : r.2 ∈ (chartAt (Vec d) p).source) :
    Lorentz.box B a r = P.box (localField p a) (coord p r) := by
  rw [h.box,Lorentz.box,read_time ha hr,lap_chart ha hB hr]
  simp only [read_second a hr]
  rfl

theorem Matches.product (h : Matches P B p (coord p r)) (ha : Local (d:=d) a r)
    (hb : Local (d:=d) b r) (hr : r.2 ∈ (chartAt (Vec d) p).source) :
    Lorentz.G B a b r = P.form (localField p a) (localField p b) (coord p r) := by
  rw [h.form,Lorentz.G,dot_chart ha hb B hr,ha.temporal hr,hb.temporal hr]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_right_comm]
  rfl

omit [MeasurableSpace X] [T2Space X] in
theorem local_congr (hr : r.2 ∈ (chartAt (Vec d) p).source) (he : a =ᶠ[𝓝 r] b) :
    localField p a =ᶠ[𝓝 (coord (d:=d) p r)] localField p b := by
  have hd := (decode_regular (z:=coord p r) ((chartAt _ _).map_source hr)).continuousAt.tendsto
  rw [decode_coord hr] at hd
  exact he.comp_tendsto hd

theorem Operator.congr (P : Operator d) (he : f =ᶠ[𝓝 z] g) :
    P.box f z = P.box g z := by
  have h (v : Site d) : δ v f =ᶠ[𝓝 z] δ v g :=
    (he.fderiv (𝕜:=ℝ)).mono fun _ h ↦ DFunLike.congr_fun h v
  simp only [Operator.box]
  simp only [δ,he.fderiv_eq,(h _).fderiv_eq]

end Waves

end Rays

end RobustWave
