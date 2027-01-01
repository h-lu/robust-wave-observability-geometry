module

public import Solution.ModeLinear

/-! Finite expansions and scaled model columns for a selected mesh point. -/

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
namespace Mode
open Measurement Scene
open Select (ColumnIndex)
variable {n : ℕ} {C : Scene B r f A} (D₀ : Mode d n) (P : C.Panel)
  {l h k m σ α : ℝ} {i : ColumnIndex d} {q : ℝ × X} {a₀ : Guide.Setup d}
  {W₁ W₂ : ℝ × X → ℝ}


variable {P} {E : Type*} {s₀ : Finset E} {Y : (E → ℝ) → ℝ × X → ℝ} {G : E → ℝ × X → ℝ}

section
variable [IsManifold (Iₑ d) ∞ X]

theorem linear (hq : q ∈ P.outer) (hg : ∀ i ∈ s₀, Local (d:=d) (G i) q)
    (u : E → ℝ) :
    Local (d:=d) (∑ i ∈ s₀, u i • G i) q ∧
    D₀.measure P l h (∑ i ∈ s₀, u i • G i) q =
      ∑ i ∈ s₀, u i • D₀.measure P l h (G i) q := by
  induction s₀ using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    refine ⟨Local.const 0,?_⟩
    have he := D₀.scale (l:=l) (h:=h) hq (W₁:=0) (Local.const 0) 0
    rwa [zero_smul,Select.jzero_smul] at he
  | @insert i t hi ih =>
    have hh := hg i (Finset.mem_insert_self ..)
    obtain ⟨hs,he⟩ := ih fun _ hj ↦ hg _ (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,D₀.add hq (hh.smul _) hs,D₀.scale hq hh,he]
    exact ⟨(hh.smul _).add hs,rfl⟩

theorem affine (hq : q ∈ P.outer) (hg : ∀ i ∈ s₀, Local (d:=d) (G i) q)
    (hy : Local (d:=d) (Y 0) q) (u : E → ℝ)
    (he : Y u =ᶠ[𝓝 q] Y 0 + ∑ i ∈ s₀, u i • G i) :
    D₀.measure P l h (Y u) q = D₀.measure P l h (Y 0) q +
      ∑ i ∈ s₀, u i • D₀.measure P l h (G i) q := by
  obtain ⟨hs,hh⟩ := D₀.linear (l:=l) (h:=h) hq hg u
  rw [D₀.congr hq he,D₀.add hq hy hs,hh]

end

structure Hit (P : C.Panel) (a : Guide.Setup d) (σ : ℝ) (q : ℝ × X) : Prop where
  exposed : P.Exposure a σ
  outer : q ∈ P.outer
  mesh : dist (coord C.p q) a.z ≤ (a.k^P.n)⁻¹
  middle : dist (coord C.p q) a.z < σ⁻¹/2
  trace : D₀.flag → fixed C.H a.z = 0
  bulk : ¬ D₀.flag → -a.k⁻¹ ≤ r q.2 ∧
    P.K*(|q.1-a.z.1|+a.k⁻¹) < C.H a.z.2

variable {D₀}
theorem Hit.model (hh : D₀.Hit P a₀ σ q) (i : ColumnIndex d) :
    ‖D₀.measure P (a₀.k^24)⁻¹ (P.G.gain D₀.flag i a₀) (P.column D₀.flag i a₀ σ) q -
      Select.Screen.trim (D₀.axes P) (Select.Screen.model (P.G.pencil a₀.z a₀.k) i)‖ ≤
      2*(a₀.k^10)⁻¹ := by
  have ha := hh.exposed.check hh.outer.2 hh.mesh
  cases D₀
  · have he := (Panel.local_column (i:=i) (a₀:=a₀) (σ:=σ) (w₀:=true) hh.outer).trans
      ((hh.exposed.fits.inner hh.middle).mul (EventuallyEq.refl _ _))
    rw [one_mul] at he
    refine le_trans (le_of_eq ?_) (ha.wall (hh.trace rfl) i)
    exact congrArg (fun v ↦ ‖v - _‖) (P.U.face.congr he)
  obtain ⟨hr,hs⟩ := hh.bulk (by simp [flag])
  have he := hh.exposed.single (i:=i) (w₀:=false) hh.outer hh.middle hr hs
  refine le_trans (le_of_eq ?_) (ha.plain i)
  exact congrArg (fun v ↦ ‖v - _‖) (P.U.full.congr he)

end Mode

end Rays

end RobustWave
