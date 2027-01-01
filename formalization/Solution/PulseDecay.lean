module

public import Solution.PulseWeight
public import Solution.EdgeRates

/-! Estimates in the cutoff annulus and on the plateau of the positive wave. At the outer transition the positive wave is negligible compared to the side weights. -/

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

namespace Pulse
variable (P : Pulse G)


theorem fades (r : X → ℝ) : (P.start r).Fades := by
  refine ⟨P.a,P.pos,?_⟩
  intro p q hq
  have he := (P.off q ((G.major q).trans hq)).eq_of_nhds
  simp only [start,Pi.add_apply,base,Pi.mul_apply,he,Pi.zero_apply,zero_mul,add_zero]

theorem level_le (hq : P.a ≤ G.inside q) : G.level q ≤ 1 + P.a⁻¹ :=
  add_le_add le_rfl (inv_anti₀ P.pos (hq.trans (G.major q)))

theorem annulus (hl : P.a ≤ G.inside q) (hu : G.inside q ≤ 2*P.a) (p₀ : Fuel) (r : X → ℝ) :
    P.seed r p₀ q ≤ exp (-1*p₀.l) * Core.value B (fixed r) 0 q * G.side p₀.l q := by
  let M := (1+P.a⁻¹)^2+1
  have he : p₀.N • P.φ =ᶠ[𝓝 q] fun _ ↦ p₀.N * (-M) :=
    (P.low q hu).mono fun _ h ↦ congrArg (p₀.N * ·) h
  rw [seed,Core.plateau B (fixed r) he,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (Core.positive ..).le
  change exp _ ≤ _ * exp (-p₀.l * G.level q ^ 2)
  rw [←exp_add,exp_le_exp]
  have hp := Front.level_gt (P.pos.trans_le (hl.trans (G.major q)))
  have hh := pow_le_pow_left₀ (zero_le_one.trans hp.le) (P.level_le hl) 2
  have hg := mul_le_mul_of_nonneg_left hh p₀.lpos.le
  have hn := mul_le_mul_of_nonneg_right p₀.amplifies (show 0 ≤ M by unfold M; positivity)
  unfold M at *
  linarith

variable [IsManifold (Iₑ d) ∞ X] [T2Space X]
variable (hB : Admissible B) (hr : Factor B r)
include hB hr

theorem center (q : ℝ × X) : Local (d:=d) (Core.value B (fixed r) 0) q :=
  (Core.regular hB (Local.of_reg hr.fixed_reg) (hr.positive_denom hB q).ne'
    (Local.const 0)).2.2.1

theorem small_seed (ht : (P.start r).Test r T F)
    (hl : ∀ᶠ i in R.l, P.a ≤ G.inside (T.atPt i)) (hu : ∀ᶠ i in R.l, G.inside (T.atPt i) ≤ 2*P.a) :
    Grade W 1 true (T.get (P.seed r ∘ F)) := by
  have h₁ := ht.toJourney.decay_bounded (hl.mono fun _ h ↦ P.level_le h) zero_lt_one
  have h₂ := Poly.lim (R:=R) ((center hB hr T.limit).reg.continuousAt.tendsto.comp T.tend)
  apply Grade.quick
  apply ((h₁.mul h₂).mul ht.side.poly).mono
  filter_upwards [hl,hu,W.pos] with i hi hi' hp
  rw [normalized,Pi.div_apply,Pi.pow_apply,zpow_one,Track.get,Function.comp_apply,seed,abs_of_pos (div_pos (Core.positive ..) hp)]
  refine le_trans ?_ (le_abs_self _)
  simp only [normalized,Pi.mul_apply,Pi.div_apply,zpow_one,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (P.annulus hi hi' (F i) r) hp.le

theorem deep (ht : (P.start r).Test r T F)
    (hl : ∀ᶠ i in R.l, G.pad < G.inside (T.atPt i)) :
    Grade W 1 true (fun i ↦ G.side (F i).l (T.atPt i)) := by
  have h₂ := ((center hB hr T.limit).reg.continuousAt.tendsto.comp T.tend).inv₀ (Core.positive ..).ne'
  apply Grade.quick
  apply (ht.toRoute.side_rapid.mul (Poly.lim h₂)).mono
  filter_upwards [hl,ht.weighs,W.pos] with i hi he hp
  have hφ : (F i).N • P.φ =ᶠ[𝓝 (T.atPt i)] fun _ ↦ (0:ℝ) := by
    filter_upwards [P.high _ hi.le] with z hz
    simp [hz]
  have hu : P.base r (F i) (T.atPt i) = Core.value B (fixed r) 0 (T.atPt i) := by
    rw [base,Pi.mul_apply,(P.on _ (P.small.trans hi).le).eq_of_nhds,Pi.one_apply,one_mul,seed,
      Core.plateau B (fixed r) hφ,exp_zero,one_mul]
  change G.pool (F i).l (T.atPt i) + P.base r (F i) (T.atPt i) = W.val i at he
  rw [normalized,Pi.div_apply,Pi.pow_apply,zpow_one,abs_of_pos (div_pos (G.side_pos ..) hp)]
  refine le_trans ?_ (le_abs_self _)
  rw [Pi.mul_apply,←div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (G.side_pos ..).le (Core.positive ..)
  exact hu.symm.trans_le ((le_add_of_nonneg_left (G.pool_nonneg _ _)).trans_eq he)

end Pulse

end Rays

end RobustWave
