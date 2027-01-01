module

public import Solution.SurveyBounds

/-! A physical mesh hit controls the affine family with an explicit cost involving only the side-to-total weight ratio and polynomial factors. -/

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
variable {ι : Type} {R : Scale ι} {W : Weight R} {T : Track d X W}
  {D L M N : ι → ℝ} {c : Bool} {e : ℤ}
open Divide Optics Waves
open scoped Classical
open Select (ColumnIndex)
variable {r : X → ℝ} {A : MassLaw d X} {f : ℝ × X → ℝ}
  {z z₁ z₂ : Site d} {n m w : ℕ} {J₀ : ℝ} {p₀ : Fuel} {q₀ q₁ : ℝ × X}
open Packet
variable {F : ι → Fuel} {Z : ι → ℝ × X} {J₁ : ι → ℝ}
  {Y : ι → Site d} {L₁ : ι → Site n} {U : Depot G r A}
  {V : Kit G r A n} {Q₀ : Anchor G} {H₀ : Family ι X} {u : ι → Coeff G r A}
  {y : Coeff G r A} {j₀ : ℕ} {t₁ : ι → ℕ} {D₀ : Mode d n}
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]

namespace Kit

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem price_ratio {h x y v : ℝ} (hx : 0 < x) (hy : 0 < y) (hv : 0 < v) (hh : 0 < h)
    (he : x ≤ exp 1*y) : h/(v⁻¹*y) ≤ v*exp 1*(h/x) := by
  field_simp
  linarith

def fee (V : Kit G r A n) (Q₀ : Anchor G) (p₀ : Fuel) (e j : ℕ) (q : ℝ × X) :=
  (p₀.width V.w (bandNo j))^10 * (p₀.width e (bandNo j) * exp 1 *
    (Q₀.H p₀ q / G.side p₀.l q))

theorem Eligible.control (hq : V.Eligible U p₀ j q)
    (hU : U ∈ V.deck.s) (ht : V.deck.Ready p₀) (hy : Local (d:=d) (Q₀.field p₀) q)
    {M : ℝ} (hm : 0 ≤ M) (he : V.fee Q₀ p₀ m j q ≤ M)
    (hs : ((V.keys p₀ (cutoff G q)).card:ℝ) ≤ M)
    (hb : ∀ y ∈ Select.cube (Key G r A),
      ‖V.mode.measure U.P (V.length p₀ j) ((Q₀.H p₀ q)⁻¹) (V.trial Q₀ p₀ m y) q‖ ≤ M) :
    Select.Control (Select.Budget.cost M) (V.readings Q₀ U p₀ m j (U.place V.mode q)) := by
  obtain ⟨z,hz,hh,hr⟩ := U.mesh_hit (ht _ hU) V.order V.apart hq.2
  have hd := hq.2.1.band.1
  have hp := Q₀.pos p₀ hd
  have hj := bandNo_one j
  have ha := amplitude_pos G p₀ m hj z
  have heq : V.readings Q₀ U p₀ m j (U.place V.mode q) =
      fun y ↦ Select.reading (V.mode.measure U.P (V.length p₀ j) ((Q₀.H p₀ q)⁻¹)
        (V.trial Q₀ p₀ m y) q) := by funext y; rw [readings,hq.data]
  rw [heq]
  apply hh.control (Y:=V.trial Q₀ p₀ m) (G:=V.atom p₀ m) ha hp
    (fun _ hx ↦ Local.of_reg (atom_reg ht hx m)) (by rwa [trial_zero])
    (affine ht hd Q₀ m) _ hm hb (hs.trans (Select.Budget.ge hm))
  · apply Select.Budget.price hm
    exact (mul_le_mul_of_nonneg_left
      (price_ratio (G.side_pos p₀.l q) (G.side_pos p₀.l z) (p₀.width_pos hj m) hp hr)
        (by positivity : 0 ≤ (p₀.width V.w (bandNo j))^10)).trans he
  intro i
  refine ⟨(U,j,z,i),V.mem_keys.mpr ⟨hU,?_,hz⟩,rfl⟩
  have hu : (j:ℝ)+1 ≤ G.level q := hq.2.1.band.2.2.1
  change j < cutoff G q
  exact_mod_cast (by linarith [cutoff_big hd,Front.level_gt hd] : (j:ℝ) < cutoff G q)

end Kit

end Rays

end RobustWave
