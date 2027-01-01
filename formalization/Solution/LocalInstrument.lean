module

public import Solution.OpenRecovery

/-! Local evaluation of the smoothed states and richness of states supported in a prescribed patch. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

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
open Dirichlet
variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]
local notation "H₁" => Lp (Vec 1) 2 B.vol
variable {Y : Atlas B} {S : Set X} {w : Lp (Vec 1) 2 B.vol}


def state (hB : Admissible B) (Y : Atlas B) (w : H₁) : X → ℝ :=
  Y.paint (0 : Fin 1) (resolve hB 1 (d+10) w)

def enabled (hB : Admissible B) (S : Set X) : Set H₁ :=
  {w | ∃ U : Core hB 1, resolve hB 1 (d+10) w = Core.embed hB 1 U ∧
    ∀ q ∉ S, U.rep =ᶠ[𝓝 q] 0}

structure Instrument (hB : Admissible B) (Y : Atlas B) (p : X) (x : V) where
  F : H₁ → V → ℝ
  vary : Vary 9 F
  zero : F 0 = 0
  O : Set V
  near : O ∈ 𝓝 x
  target : O ⊆ (chartAt (Vec (d+1)) p).target
  read : ∀ w, EqOn (F w) (view p (state hB Y w)) O
  reg : ∀ w, Nice (state hB Y w) → Sm (F w)

theorem instrument_exists (hB : Admissible B) (Y : Atlas B) (hx : x ∈ (cₚ).target) :
    Nonempty (Instrument hB Y p x) := by
  let c := cₚ
  obtain ⟨A,ha,he⟩ := Y.paint_op hB (0 : Fin 1) (p:=d+10) (k:=9) (by omega)
  obtain ⟨ψ,hψ,_,h₁,_,ht⟩ := (isCompact_singleton (x:=x)).exists_contDiff_cutoff_eventuallyEq_one
    c.open_target (singleton_subset_iff.mpr hx)
  let Z := ψ • (A ∘ c.symm)
  have hz : ContDiff ℝ 9 Z := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport ψ
    · have hr := (ha _).comp y ((chart_inv_smooth (ht hy)).of_le (by simp))
      exact (hψ.contDiffAt.of_le (by simp)).smul hr.contDiffAt
    refine (contDiffAt_const (c:=(0:H₁ →L[ℝ] ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hh
    simp [Z,hh]
  let O := c.target ∩ {y | ψ y = 1}
  let F (w : H₁) (y : V) := Z y w
  have hF : Vary 9 F := (hz.comp contDiff_snd).clm_apply contDiff_fst
  refine ⟨F,hF,funext fun _ ↦ map_zero _,O,inter_mem (c.open_target.mem_nhds hx)
    (h₁ x rfl),inter_subset_left,?_,?_⟩
  · intro w y hy
    simp [F,Z,show ψ y=1 from hy.2,view,state,he,c]
  intro w hw
  have hf : F w = ψ * view p (state hB Y w) := by
    ext y
    simp [F,Z,view,state,he,c]
  rw [hf]
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ tsupport ψ
  · exact hψ.contDiffAt.mul (view_smooth (ht hy) hw)
  apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hh
  simp [hh]

namespace Instrument
variable (I : Instrument hB Y p x)

theorem rich (hS : S ∈ 𝓝 ((cₚ).symm x)) : Rich B p x (fun i : enabled hB S ↦ I.F i) := by
  refine ⟨d+10,S,hS,?_⟩
  intro a ha hf hs
  obtain ⟨w,hw,hh⟩ := hf.original hB (0:Fin 1) ha (by omega) Y
  have hu : w ∈ enabled hB S := by
    refine ⟨_,hw,?_⟩
    intro q hq
    rw [axisTest_rep]
    filter_upwards [hs q hq] with z hz
    simp [onAxis,hz]
  refine ⟨⟨w,hu⟩,I.vary.atParam w,ha,Agrees.of_interior
    (I.target (mem_of_mem_nhds I.near)) ?_⟩
  filter_upwards [I.near] with y hy hi
  exact (I.read w hy).trans (hh _ (interior_subset hi))

theorem qualifies (ha : Nice (state hB Y w)) (hf : Compatible.Fits B 2 (state hB Y w)) :
    Qualified B p I.O (I.F w) :=
  ⟨I.reg w ha,_,ha,hf,I.read w⟩
end Instrument

end Recovery

end RobustWave
