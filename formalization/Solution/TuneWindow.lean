module

public import Solution.TuneTarget

/-! Uniform tolerance for all full and wall displays throughout a neighborhood of the launch. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass

open Layer Rays Rays.Divide
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X]
  {hB : Admissible B} {p q : X}
local notation "V" => Vec (d+1)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Nice" => ContMDiff Iₘ Iᵣ ∞
local notation "cₚ" => chartAt (Vec (d+1)) p
variable {f g u v R : Vec (d+1) → ℝ} {x y z : Vec (d+1)} {a b r : X → ℝ}
  {P : Model (d+1)} {k : ℕ}
variable (A : Compass B r)
local notation "cₐ" => chartAt (Vec (d+1)) A.p
open Select Measurement
variable (C : Pencil (d+1)) (i : ColumnIndex (d+1))


abbrev WindowPoint (d : ℕ) := ℝ × Vec d × ℝ × ℝ

def fullTrial (x : V) (z : WindowPoint (d+1)) :=
  let U := A.trial C i x
  U.display A.allDirs (z.1,z.2.1,
    -A.P.op (U.test z.1 z.2.1).f z.2.1 - z.2.2.1^2 * U.c + z.2.2.2)
def faceTrial (x : V) (z : WindowPoint (d+1)) :=
  let U := A.trial C i x
  U.display (cross A.U) (z.1,z.2.1,-(U.c*U.τ^2) - z.2.2.1^2 * U.c + z.2.2.2)
def price (x : V) (z : WindowPoint (d+1)) :=
  let U := A.trial C i x
  max ‖(A.allMeter z.2.1).input (U.test z.1 z.2.1)‖ ‖U.wallInput (cross A.U) (z.1,z.2.1)‖

def Clear (x : V) (s K : ℝ) (z : WindowPoint (d+1)) :=
  ∀ i, A.price C i x z ≤ K ∧
    ‖A.fullTrial C i x z - Screen.trim (idSpace (d+1)) (Screen.model C i)‖ ≤ s ∧
    ‖A.faceTrial C i x z - Screen.trim (n:=d) A.U.axis.axes (Screen.model C i)‖ ≤ s

omit [IsManifold Iₘ ∞ X] in
theorem display_cont (x : V) :
    Continuous (A.price C i x) ∧ Continuous (A.fullTrial C i x) ∧ Continuous (A.faceTrial C i x) := by
  let U := A.trial C i x
  have hc : Continuous (fun z : WindowPoint (d+1) ↦ (z.1,z.2.1)) := by fun_prop
  refine ⟨((U.standard_cont A.P A.allDirs).comp hc).norm.max
    ((U.wall_cont (cross A.U)).comp hc).norm,?_,?_⟩
  · exact (U.display_cont _).comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((((U.top_cont A.P).comp hc).sub (by fun_prop)).add (by fun_prop))))
  apply (U.display_cont _).comp
  fun_prop

variable {A C} {s : ℝ}
theorem Point.clear [T2Space X] (hx : A.Point x) (hC : C.N = 0) (hs : 0 < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 (0,x,0,0), A.Clear C x s K z := by
  let z : WindowPoint (d+1) := (0,x,0,0)
  obtain ⟨k,hk⟩ := (Set.finite_range (fun i ↦ A.price C i x z)).bddAbove
  obtain ⟨K,hK⟩ := exists_gt (max 0 k)
  refine ⟨K,(le_max_left _ _).trans_lt hK,?_⟩
  unfold Clear
  apply eventually_all.mpr
  intro j
  have h₀ : A.price C j x z < K :=
    lt_of_le_of_lt ((hk (mem_range_self j)).trans (le_max_right _ _)) hK
  have h₁ : A.fullTrial C j x z = Screen.trim (idSpace (d+1)) (Screen.model C j) := by
    simp only [fullTrial,z,hx.origin j hC,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,zero_mul,sub_zero,add_zero]
    exact hx.aimed j C _
  have h₂ : A.faceTrial C j x z = Screen.trim (n:=d) A.U.axis.axes (Screen.model C j) := by
    simp [faceTrial,z]
    exact hx.aimed j C _
  obtain ⟨hp,hf,ha⟩ := A.display_cont C j x
  filter_upwards [hp.continuousAt.eventually_lt continuousAt_const h₀,
    (hf.continuousAt (x:=z)).eventually (Metric.ball_mem_nhds _ hs),
    (ha.continuousAt (x:=z)).eventually (Metric.ball_mem_nhds _ hs)] with w hw hw' hw''
  rw [←h₁,←h₂,←dist_eq_norm,←dist_eq_norm]
  exact ⟨hw.le,(Metric.mem_ball.mp hw').le,(Metric.mem_ball.mp hw'').le⟩

end Recovery.Compass

end RobustWave
