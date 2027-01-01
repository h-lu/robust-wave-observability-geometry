module

public import Solution.FrameNeighborhood

/-! Uniform quantitative controllability by localized real launch columns on both parts of a patch. -/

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
open Dirichlet
variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]
local notation "H₁" => Lp (Vec 1) 2 B.vol
variable {Y : Atlas B} {S : Set X} {w : Lp (Vec 1) 2 B.vol}
open Transmute
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Reg" => ContMDiff Iₛ Iᵣ ∞
variable {D : Modes hB 1} {T M N t : ℝ}
variable (D : Modes hB 1) (Y : Atlas B) (A : Compass B r)
local notation "cₐ" => chartAt (Vec (d+1)) A.p


def fullRow (C : Column D M T) (N t : ℝ) := ordinary (d:=d) A.p (C.wave Y N) t
def wallRow (C : Column D M T) (N t : ℝ) (y : V) :=
  wallRead A.p (cross A.U) A.P (A.normal y) (C.wave Y N) (C.part Y A.factor N) t y

def Reaches (C : Fin k → Column D M T) (K N t : ℝ) (y : V) :=
    (A.R y = 0 → Solves K (fun i ↦ wallRow D Y A (C i) N t y)) ∧
    (A.R y ≠ 0 → Solves (K*(1+(|A.R y|^15)⁻¹)) (fun i ↦ fullRow D Y A (C i) N t y))

theorem launch (h : Room M T) (hS : S ∈ 𝓝 ((cₐ).symm x)) (hx : A.ready x)
    (hq : (cₐ).symm x ∈ B.D) :
    ∃ k, ∃ C : Fin k → Column D M T, (∀ i, confines (C i) Y S) ∧
      ∃ K : ℝ, 0 < K ∧ ∃ U ∈ 𝓝 x,
        ∀ᶠ N : ℝ in atTop, ∀ t : ℝ, |t| ≤ (N^8)⁻¹ → ∀ y ∈ U, Reaches D Y A C K N t y := by
  obtain ⟨W⟩ := shield hB hS
  have hp := hx.atPoint
  obtain ⟨I⟩ := instrument_exists hB Y hp.profile.target
  have hs := I.rich W.home
  have ht : ∀ᶠ y in 𝓝 x, I.O ∈ 𝓝 y := eventually_eventually_nhds.mpr I.near
  by_cases hz : A.R x = 0
  · obtain ⟨J⟩ := straight hp.profile.reg hz (hp.profile.unit hB A.factor hz)
    have hW : Face B A.p r A.P (cross A.U) J :=
      ⟨hB,A.factor,hp.profile,hx.mono fun _ hy ↦ hy.acts,(hp.wall hz).1⟩
    obtain ⟨k,Z,he,K,hK,hz'⟩ := wall_control I.vary I.zero hs hW
      (cross_free A.U hp.aligned) I.near
    obtain ⟨C,hc,O,hO,hh⟩ := list_launch D Y h W Z he hz'
    refine ⟨k,C,hc,K,hK, O ∩ {y | I.O ∈ 𝓝 y ∧ A.Point y ∧
      (A.R y = 0 → ∀ n, δ n A.R y = -1 → ∀ C : Column D M T, ∀ N t,
        wallRead A.p (cross A.U) A.P n (C.wave Y N) (C.part Y A.factor N) t y =
          faceReader A.P J (cross A.U) I.F (C.data N t,y))},
      inter_mem hO (ht.and (hx.and (ambient_face hW I))),?_⟩
    filter_upwards [hh] with N hn t ha y hy
    obtain ⟨h₀,h₁⟩ := hn t ha y hy.1
    obtain ⟨ho,hy',hf⟩ := hy.2
    constructor
    · intro hy
      have hi i := hf hy _ (hy'.wall hy).2 (C i) N t
      unfold wallRow
      simp_rw [hi]
      exact h₀
    intro hy
    unfold fullRow
    simp_rw [Column.raw_eq _ Y N t I ho]
    apply (h₁ hy (fun i ↦ (C i).valid Y N t I)).mono
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hK.le
  have hi : (cₐ).symm x ∈ interior B.D := by
    by_contra hc
    exact hz (hp.profile.eval.trans (A.factor.on _ ⟨subset_closure hq,hc⟩))
  obtain ⟨k,Z,he,K,hK,hz'⟩ := interior_control I.vary I.zero hs hp.profile.target hi
  obtain ⟨C,hc,O,hO,hh⟩ := list_launch D Y h W Z he hz'
  refine ⟨k,C,hc,K,hK,O ∩ {y | I.O ∈ 𝓝 y ∧ A.R y ≠ 0},
    inter_mem hO (ht.and (hp.profile.reg.continuous.continuousAt.eventually_ne hz)),?_⟩
  filter_upwards [hh] with N hn t ha y hy
  refine ⟨fun h ↦ (hy.2.2 h).elim,fun _ ↦ ?_⟩
  unfold fullRow
  simp_rw [Column.raw_eq _ Y N t I hy.2.1]
  exact (hn t ha y hy.1).mono (le_mul_of_one_le_right hK.le (by simp))

end Recovery.Compass

end RobustWave
