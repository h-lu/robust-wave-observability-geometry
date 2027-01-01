module

public import Solution.PlaneProduct

/-! Joint smoothness of the three spatial multipliers, prior to choosing the supporting point as a function of frequency. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Aperture
open Real
open scoped FourierTransform
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {ξ η x : Vec d} {b t : ℝ} {Ω K S : Set (Vec d)}
    {f g : Vec d → ℂ} {u v : ℝ × Vec d → ℂ}
open Layers Layer
variable {e : Vec d} {z : ℝ × Vec d} {r a s m ρ : ℝ}
open Beam
namespace Cut
variable (C : Cut Ω K b) {p : Vec d}


abbrev Params (d : ℕ) := ℝ × Vec d × Vec d

def points : Set (Params d) := J b ×ˢ Metric.sphere 0 1 ×ˢ tsupport C.χ

theorem points_compact : IsCompact C.points :=
  isCompact_Icc.prod ((isCompact_sphere _ _).prod C.comp)

def argument (z : Params d × Vec d) := covector z.1.2.1 (z.1.1,z.2)

theorem argument_reg (d : ℕ) : Sm (argument (d := d)) := by
  unfold argument
  simp only [covector_apply]
  exact ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).inner ℝ contDiff_snd).sub
    (contDiff_fst.comp contDiff_fst)

def gateMap (q : Params d) := C.gate q.2.1 q.2.2 q.1

theorem gateMap_reg : Sm C.gateMap := by
  unfold gateMap gate
  exact smoothTransition.contDiff.comp
    (show Sm (fun q : Params d ↦ (b + q.1 - ⟪q.2.1,q.2.2⟫ - C.δ)/C.δ) from
      (((contDiff_const.add contDiff_fst).sub ((contDiff_fst.comp contDiff_snd).inner ℝ
        (contDiff_snd.comp contDiff_snd))).sub contDiff_const).div_const _)

theorem slope_der (q : Params d) (x : Vec d) :
    C.slope q x = Layer.δ (1,0) C.gateMap (argument (q,x),q.2) := by
  let i : ℝ → Params d := fun s ↦ (s,q.2)
  have h := (C.gateMap_reg.differentiable (by simp) (argument (q,x),q.2)).hasFDerivAt.comp_hasDerivAt
    (f := i) (argument (q,x)) ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  exact h.deriv

def liftArg (z : Params d × Vec d) : Params d := (argument z,z.1.2)

theorem liftArg_reg (d : ℕ) : Sm (liftArg (d := d)) :=
  (argument_reg d).prodMk (contDiff_snd.comp contDiff_fst)

theorem front_reg : Sm (Function.uncurry C.front) := by
  change Sm (C.gateMap ∘ liftArg)
  exact C.gateMap_reg.comp (liftArg_reg d)

theorem slope_reg : Sm (Function.uncurry C.slope) := by
  have h : Function.uncurry C.slope = Layer.δ (1,0) C.gateMap ∘ liftArg :=
    funext (fun z ↦ C.slope_der z.1 z.2)
  rw [h]
  exact (δ_reg C.gateMap_reg (1,0)).comp (liftArg_reg d)

theorem lapl_reg : Sm (lapl C.χ) :=
  ContDiff.sum (fun i _ ↦ δ_reg (δ_reg C.reg (axis i)) _)

theorem proj_reg : Sm (fun z : Params d × Vec d ↦ proj C.χ z.1.2.1 z.2) :=
  ContDiff.sum fun i _ ↦ ((δ_reg C.reg (axis i)).comp contDiff_snd).mul
    ((axial i).contDiff.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)))

theorem low_reg : Sm (Function.uncurry C.low) :=
  (C.front_reg.mul (C.lapl_reg.comp contDiff_snd)).neg.sub
    ((contDiff_const.mul C.slope_reg).mul C.proj_reg)

theorem high_reg : Sm (Function.uncurry C.high) :=
  (contDiff_const.mul C.front_reg).mul C.proj_reg

theorem mult_reg {M : Params d → Vec d → ℝ} (hM : Sm (Function.uncurry M)) (q : Params d) :
    Sm (cx (M q)) := cx_reg (hM.comp (contDiff_const.prodMk contDiff_id))

def control (P : Set (Params d)) (M : Params d → Vec d → ℝ) (S : Set (Vec d)) (c : ℝ) :=
  0 ≤ c ∧ ∀ q ∈ P, ∀ f : Vec d → ℂ, Slice f → (∀ x ∉ S, f x = 0) →
    ∀ ξ, ‖𝓕 (cx (M q) * f) ξ‖^2 ≤ c * env f ξ

theorem control_exists {M : Params d → Vec d → ℝ} (hM : Sm (Function.uncurry M))
    (hS : IsCompact S) : ∃ c, control C.points M S c := by
  obtain ⟨κ,hκ,_,h1,hc,_⟩ := hS.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (subset_univ _)
  let G (z : Params d × Vec d) := cx κ z.2 * cx (M z.1) z.2
  have hG : Sm G := ((cx_reg hκ).comp contDiff_snd).mul (cx_reg hM)
  have hh (q : Params d) (_ : q ∈ C.points) (x : Vec d) (hx : x ∉ tsupport κ) :
      part G q x = 0 := by simp [part,G,cx,image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨A,hA,h⟩ := uniform_decay C.points_compact hc hG hh
  refine ⟨A ^ 2 * budget d,mul_nonneg (sq_nonneg _) (budget_nonneg _),?_⟩
  intro q hq f hf ho ξ
  have he : cx (M q) * f = part G q * f := by
    funext x
    by_cases hx : x ∈ S
    · simp [part,G,cx,(h1 x hx).self_of_nhds]
    simp [ho x hx]
  rw [he]
  exact hf.majorize ⟨part_reg hG q,part_support hc hh hq⟩ hA.le (h q hq) ξ

end Cut

end Aperture

end RobustWave
