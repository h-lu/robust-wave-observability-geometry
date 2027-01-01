module

public import Solution.TubeData

/-! The transverse scale enters the differentiated profiles smoothly, including at inverse scale zero. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Waves

open Layer Real Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ} {x y z u v : Site d} {s t l k r : ℝ} {a b f g h V : Site d → ℝ}
variable {P : Operator d} {m n : ℕ} {q : ℝ}

namespace Tube
variable (T : Tube d) {ξ : Vec d} {Y : Env d} {A C : Profile d} {p : Knobs} {y₀ : Site d}


theorem step_eq (hp : p.1 ≠ 0) (ξ : Vec d) (y₀ z u : Site d) :
    T.step u (T.place p ξ y₀ z) = p.1 • fderiv ℝ (T.place p ξ y₀) z u := by
  have hi := hasFDerivAt_prodMk_right (𝕜 := ℝ) ξ z
  have hz := (T.back_reg.differentiable (by simp) (ξ,z)).hasFDerivAt.comp z hi
  have ha := (hasFDerivAt_const (𝕜 := ℝ) p z).prodMk
    (hi.prodMk ((hz.sub_const y₀).const_smul p.1⁻¹))
  rw [show fderiv ℝ (T.place p ξ y₀) z = _ from ha.fderiv]
  change ((0:Knobs),((0:Vec d),p.1 • u),fderiv ℝ T.back (ξ,z) (0,u)) =
    (p.1 • (0:Knobs),(p.1 • (0:Vec d),p.1 • u),
     p.1 • p.1⁻¹ • fderiv ℝ T.back (ξ,z) (0,u))
  rw [smul_zero,smul_zero,smul_inv_smul₀ hp]

theorem D_eq (hp : p.1 ≠ 0) (ha : Sm A) (ξ : Vec d) (y₀ z u : Site d) :
    T.lift (T.D u A) p ξ y₀ z = p.1 * δ u (T.lift A p ξ y₀) z := by
  change fderiv ℝ A _ (T.step u (T.place p ξ y₀ z)) =
    p.1 * fderiv ℝ (A ∘ T.place p ξ y₀) z u
  rw [T.step_eq hp,map_smul,fderiv_comp _ (ha.differentiable (by simp) _)
      ((T.place_reg ..).differentiable (by simp) _)]
  rfl

theorem DD_eq (hp : p.1 ≠ 0) (ha : Sm A) (ξ : Vec d) (y₀ z u v : Site d) :
    T.lift (T.D u (T.D v A)) p ξ y₀ z = p.1^2 * δ u (δ v (T.lift A p ξ y₀)) z := by
  have hh : T.lift (T.D v A) p ξ y₀ = p.1 • δ v (T.lift A p ξ y₀) :=
    funext fun z ↦ T.D_eq hp ha ξ y₀ z v
  rw [T.D_eq hp (T.D_reg ha v),hh,Select.dir_smul (δ_reg (T.lift_reg ha ..) _),
    Pi.smul_apply,smul_eq_mul,pow_two,mul_assoc]

def res (A : Profile d) (Y : Env d) :=
  ((∑ i, ∑ j, T.op.coeff i j Y.2.1.2 * T.D (basisST i) (T.D (basisST j) A) Y) +
    Y.1.1 * ∑ i, T.op.drift i Y.2.1.2 * T.D (basisST i) A Y) -
      T.pot (Y.1,Y.2.1.2) * A Y

theorem res_reg (ha : Sm A) : Sm (T.res A) :=
  ((ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    ((T.op.reg i j).comp contDiff_snd.fst.snd).mul (T.D_reg (T.D_reg ha _) _)).add
      (contDiff_fst.fst.mul (ContDiff.sum fun i _ ↦
        ((T.op.smooth i).comp contDiff_snd.fst.snd).mul (T.D_reg ha _)))).sub
        ((T.pot_reg.comp (contDiff_fst.prodMk contDiff_snd.fst.snd)).mul ha)

theorem res_eq (hp : p.1 ≠ 0) (ha : Sm A) (ξ : Vec d) (y₀ : Site d)
    (hv : T.pot (p,z) = p.1^2 * V z) :
    T.res A (T.place p ξ y₀ z) = p.1^2 * T.op.defect V (T.lift A p ξ y₀) z := by
  change ((∑ i, ∑ j, T.op.coeff i j z * T.lift (T.D (basisST i) (T.D (basisST j) A)) p ξ y₀ z) +
    p.1 * ∑ i, T.op.drift i z * T.lift (T.D (basisST i) A) p ξ y₀ z) -
      T.pot (p,z) * T.lift A p ξ y₀ z = _
  simp only [hv,T.DD_eq hp ha,T.D_eq hp ha,Operator.defect,Operator.box,
    mul_sub,mul_add,Finset.mul_sum]
  simp only [pow_two,mul_left_comm,mul_assoc,mul_comm]


end Tube

end Rays.Waves

end RobustWave
