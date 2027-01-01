module

public import Solution.OrderedMass

/-! The logarithm of the large frequency scale is negligible compared with the weight exponent, uniformly in the band. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {ι : Type*} {P : StarFront.Region d} {Ω : Set (Vec d)}
    {Q : ι → Batch P} {J : ι → ℝ} {j : ι → ℕ} {u : ι → Coeff P} {x : ι → Flat d}
    {l : Filter ι} {v : Ultrafilter ι}

open StarFront

theorem outer_large (P : Region d) :
    Tendsto (fun Q : Batch P ↦ Q.μ) (outer P) atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  apply outer_iff.mpr
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  have hu : Tendsto (fun N : ℝ ↦ s*N) atTop atTop := tendsto_id.const_mul_atTop hs'
  have he : Tendsto (fun N ↦ exp (s*(s*N))) atTop atTop :=
    tendsto_exp_atTop.comp (hu.const_mul_atTop hs')
  filter_upwards [he.eventually (eventually_ge_atTop b)] with N hN A hA
  rw [hA.2.2,hA.2.1]
  exact hN

theorem outer_log (P : Region d) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∀ᶠ Q in outer P, (n:ℝ)*(log Q.μ + 1) ≤ a*Q.l := by
  apply outer_iff.mpr
  have h : Tendsto (fun s : ℝ ↦ (n:ℝ)*s) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi 0) (tendsto_id (α:=ℝ)
      (x:=𝓝 0))).const_mul (n:ℝ)
  filter_upwards [self_mem_nhdsWithin,h.eventually_lt_const (half_pos ha)] with s hs hn
  have hs' : 0 < s := hs
  have hu : Tendsto (fun N : ℝ ↦ a/2*(s*N)) atTop atTop :=
    (tendsto_id.const_mul_atTop hs').const_mul_atTop (half_pos ha)
  filter_upwards [hu.eventually (eventually_ge_atTop (n:ℝ))] with N hN A hA
  rw [hA.2.2,log_exp]
  rw [←hA.2.1] at hN
  linarith only [mul_le_mul_of_nonneg_right hn.le A.lpos.le,hN]

def Run (v : Ultrafilter ι) (Q : ι → Batch P) := Tendsto Q v (outer P)

namespace Run
variable (h : Run v Q)
include h

theorem large (hj : ∀ᶠ i in v, 1 ≤ J i) :
    Tendsto (fun i ↦ (Q i).scale (J i)) v atTop :=
  tendsto_atTop_mono' _ (hj.mono fun i hi ↦ (Q i).μ_le hi) ((outer_large P).comp h)

def stage (hj : ∀ᶠ i in v, 1 ≤ J i) : Scale ι := ⟨v,_,h.large hj⟩

theorem sweep (hj : ∀ᶠ i in v, 1 ≤ J i) : Sweep (h.stage hj) Q J := by
  refine ⟨⟨v,rfl⟩,hj,Eventually.of_forall fun _ ↦ rfl,?_⟩
  intro a ha k
  let n := (-k).toNat
  apply Below.relax (e:=-(n:ℤ)) _ (by unfold n; omega)
  have ht := h.eventually (outer_log P ha n)
  change ∀ᶠ i in (v : Filter ι), |exp _| ≤ (Q i).scale (J i) ^ (-(n:ℤ))
  filter_upwards [ht,hj] with i hi hh
  have hj' := zero_lt_one.trans_le hh
  have hp := (Q i).scale_pos hh
  rw [abs_of_pos (exp_pos _),←log_le_log_iff (exp_pos _) (by positivity),log_exp,log_zpow,
    Batch.scale,log_mul (Q i).μpos.ne' hj'.ne',Int.cast_neg,Int.cast_natCast]
  have hm := log_nonneg (show 1 ≤ (Q i).μ by linarith [(Q i).large])
  have h₁ := mul_le_mul_of_nonneg_left
    (show log (Q i).μ + log (J i) ≤ (log (Q i).μ+1)*J i by
      linarith only [le_mul_of_one_le_right hm hh,log_le_sub_one_of_pos hj']) (Nat.cast_nonneg n)
  linarith only [h₁,mul_le_mul_of_nonneg_right hi hj'.le]

end Run

end Packet

end RobustWave
