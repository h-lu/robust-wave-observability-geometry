module

public import Solution.ZeroGlue

/-! At fixed mass, approaching any side from positive heights drives the band number to infinity and again gives a sweep. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {P : StarFront.Region d} {Ω : Set (Vec d)} {Q : Batch P} {u : Coeff P}
  {v : Ultrafilter (Flat d)} {z : Flat d}

open StarFront
structure Edge (P : Region d) (z : Flat d) (v : Ultrafilter (Flat d)) : Prop where
  endpt : P.h z ≤ 0
  towards : ↑v ≤ 𝓝 z
  inner : ∀ᶠ y in v, P.Active y

namespace Edge
variable (h : Edge P z v)
include h

theorem to_zero : Tendsto P.h v (𝓝[>] 0) := by
  have ht := P.cont.continuousAt.tendsto.mono_left h.towards
  have hh : P.h z = 0 := le_antisymm h.endpt
    (ge_of_tendsto ht (h.inner.mono fun _ hi ↦ hi.2.le))
  rw [hh] at ht
  exact tendsto_nhdsWithin_iff.mpr ⟨ht,h.inner.mono fun _ hi ↦ hi.2⟩

theorem large : Tendsto P.m v atTop := by
  have hh := h.to_zero.inv_tendsto_nhdsGT_zero.const_mul_atTop P.margin
  exact tendsto_atTop_mono' _ (Eventually.of_forall fun y ↦ by
    rw [Pi.inv_apply,Region.m,div_eq_mul_inv]
    exact le_add_of_nonneg_left zero_le_one) hh

theorem ranks : Tendsto (rankAt P) v atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [h.large.eventually (eventually_ge_atTop (b+1)),h.inner] with y hy ha
  linarith only [hy,(rank_band ha).2.2.2]

def scale (Q : Batch P) : Scale (Flat d) :=
  ⟨v,fun y ↦ Q.scale (rankAt P y),h.ranks.const_mul_atTop Q.μpos⟩

theorem sweep (Q : Batch P) : Sweep (h.scale Q) (fun _ ↦ Q) (rankAt P) := by
  refine ⟨⟨v,rfl⟩,Eventually.of_forall (rank_one P),Eventually.of_forall fun _ ↦ rfl,?_⟩
  intro a ha k
  let n := (-k).toNat
  apply Below.relax (e:=-(n:ℤ)) _ (by unfold n; omega)
  have hl := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) (a*Q.l)
    (mul_pos ha Q.lpos)).comp h.ranks
  have hg : Tendsto (fun y ↦ Q.μ^n*(rankAt P y ^ n * exp (-a*Q.l*rankAt P y))) v (𝓝 0) := by
    simpa [Function.comp_def,rpow_natCast,neg_mul] using hl.const_mul (Q.μ^n)
  change ∀ᶠ y in v, |exp _| ≤ Q.scale (rankAt P y) ^ (-(n:ℤ))
  filter_upwards [hg.eventually_lt_const zero_lt_one] with y hy
  have hp := Q.scale_pos (rank_one P y)
  rw [abs_of_pos (exp_pos _),zpow_neg,zpow_natCast,←one_div,le_div_iff₀ (by positivity),Batch.scale,
    mul_pow]
  linarith only [hy]

end Edge

end Packet

end RobustWave
