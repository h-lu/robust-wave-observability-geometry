module

public import Solution.BoundaryShift

/-! Move an infinitesimally close point to the wall at exactly the same physical time and transfer the score back. -/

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


namespace BoundaryProbe
variable (h : BoundaryProbe Q₀ r R F Z q) (hq : q ∈ U.P.inner)
include h hq

def foot (U : Depot G r A) (z : Site d) : Site d :=
  (z.1,(U.P.V.up (U.P.V.down z)).2)

omit [T2Space X] in
theorem feet :
    CloseBy R (foot U ∘ U.atChart ∘ Z) (U.atChart ∘ Z) ∧
      ∀ᶠ i in R.l, fixed U.C.H (foot U (U.atChart (Z i))) = 0 := by
  have hh : ∀ᶠ i in R.l, fixed U.C.H (foot U (U.atChart (Z i))) = 0 ∧
      dist (foot U (U.atChart (Z i))) (U.atChart (Z i)) ≤ U.P.V.M * |r (Z i).2| := by
    filter_upwards [h.enters hq,h.wall.limit.abs.eventually_lt_const
      (show |(0:ℝ)| < U.P.V.M⁻¹ by rw [abs_zero]; exact inv_pos.mpr U.P.V.pos)] with i hi he
    have hu := U.P.inner_outer hi
    have hf : fixed U.C.H (U.atChart (Z i)) = r (Z i).2 := U.P.factor_eq hu
    obtain ⟨_,hv,hd⟩ := (U.P.smooth (U.atChart (Z i)) hu.2).project (by rw [hf]; exact he.le)
    refine ⟨hv,?_⟩
    rw [←hf]
    apply le_trans _ hd
    rw [foot,Prod.dist_eq,Prod.dist_eq,dist_self]
    exact max_le_max dist_nonneg le_rfl
  refine ⟨?_,hh.mono fun _ hi ↦ hi.1⟩
  apply ((Poly.const R U.P.V.M).mul_rapid h.wall).mono
  filter_upwards [hh] with i hi
  rw [abs_of_nonneg dist_nonneg,Pi.mul_apply,abs_mul,abs_of_pos U.P.V.pos]
  exact hi.2

omit [T2Space X] in
theorem foot_active :
    let Y := foot U ∘ U.atChart ∘ Z
    ∀ᶠ i in R.l, G.Active (U.fromChart (Y i)) ∧ r (U.fromChart (Y i)).2 = 0 := by
  obtain ⟨hc,he⟩ := h.feet hq
  filter_upwards [he,h.fits hq hc,h.close_band hq hc,h.time] with i hi hu hd ht
  have hh := (Depot.factor_local hu).symm.trans hi
  exact ⟨⟨⟨ht,by by_contra hn; exact (U.C.factor.outer _ hn).ne hh⟩,hd.1⟩,hh⟩

theorem score_shift (hB : Admissible B) (hv : Q₀.Valid r A) :
    let Y := foot U ∘ U.atChart ∘ Z
    Rapid R ((fun i ↦ Q₀.score (F i) (Z i)) -
      (fun i ↦ Q₀.score (F i) (U.fromChart (Y i)))) := by
  have hh := (h.feet hq).1.family (H₁:=fun i ↦ localField U.C.p (Q₀.score (F i)))
    h.pass.thin (fun _ hz ↦ h.differential hq hB hv hz)
  apply Rapid.mono hh.symm
  filter_upwards [h.enters hq] with i hi
  simp only [Pi.sub_apply,Function.comp_apply,Depot.atChart,Depot.fromChart,Real.dist_eq,abs_abs,
    show localField U.C.p (Q₀.score (F i)) (coord (d:=d) U.C.p (Z i)) =
      Q₀.score (F i) (Z i) from congrArg _ (decode_coord hi.1)]
  exact le_rfl

end BoundaryProbe

end Rays

end RobustWave
