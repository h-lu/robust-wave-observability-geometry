module

public import Solution.ExteriorSwitch
public import Solution.EdgeJets

/-! Decay of the comparison weight and polynomial growth of the cutoff at a vanishing-depth limit. -/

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


def Anchor.Fades (Q : Anchor G) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ p q, G.depth q ≤ ε → Q.H p q = G.pool p.l q

theorem Route.side_rapid (ht : Route G T F) :
    Rapid R (fun i ↦ G.side (F i).l (T.atPt i)) := by
  apply (ht.decay 1 zero_lt_one).mono
  filter_upwards [ht.depth] with i hi
  change |exp (-(F i).l * (G.level (T.atPt i)) ^ 2)| ≤ |exp _|
  rw [abs_of_pos (exp_pos _),abs_of_pos (exp_pos _),exp_le_exp,neg_one_mul,Function.comp_apply]
  exact mul_le_mul_of_nonpos_left (by nlinarith [Front.level_gt hi])
    (neg_nonpos.mpr (F i).lpos.le)

theorem Anchor.Fades.near (h : Q₀.Fades) (ht : Q₀.Test r T F) (hz : G.depth T.limit ≤ 0) :
    T.get (fun i ↦ G.pool (F i).l) =ᶠ[R.l] W.val := by
  obtain ⟨ε,hε,he⟩ := h
  filter_upwards [ht.weighs,(G.cont.continuousAt.tendsto.comp T.tend).eventually
    (ge_mem_nhds (hz.trans_lt hε))] with i hi hd
  exact (he (F i) (T.atPt i) hd).symm.trans hi

theorem Anchor.Fades.rapid (h : Q₀.Fades) (ht : Q₀.Test r T F) (hz : G.depth T.limit ≤ 0) :
    Rapid R W.val := by
  apply ((Poly.const R (G.faces.card:ℝ)).mul_rapid ht.toRoute.side_rapid).mono
  filter_upwards [h.near ht hz,ht.depth] with i hi hd
  rw [←hi,Track.get,abs_of_nonneg (G.pool_nonneg _ _)]
  exact (Front.pool_side hd (F i).lpos.le).trans (le_abs_self _)

theorem weight_decay (h : Rapid R W.val) (hf : Grade W 1 false D) : Rapid R D := by
  refine (h.mul hf.poly).congr ?_
  filter_upwards [W.pos] with i hi
  simp only [Pi.mul_apply,normalized,Pi.div_apply,zpow_one]
  exact mul_div_cancel₀ _ hi.ne'

variable [IsManifold (Iₑ d) ∞ X]

theorem Scope.switch_jets (S : Scope Q₀ r A) (h : Q₀.Fades)
    (ht : Q₀.Test r T F) (hz : G.depth T.limit ≤ 0) :
    Jets T 0 false (fun i ↦ toggle ∘ S.argument (F i)) := by
  have hg := Front.gauge_jets ht.toRoute (h.near ht hz) ht.side
  have hμ := Jets.parameter T (Grade.plain ht.carrier W)
  have hw := ((hμ.mul hg).pow S.order).cast (e₂:=0) (by simp)
  exact toggle_jets ht.thin ((Jets.fixed T (Local.of_reg S.factor.fixed_reg)).mul hw)

end Rays

end RobustWave
