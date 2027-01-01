module

public import Solution.AppliedRepair

/-! The parameter order is fixed throughout. First choose a small positive real s. Only then require the real mass N to be sufficiently large. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {P : StarFront.Region d} {x y z : Flat d} {J : ℝ}

open StarFront
def Matches (Q : Batch P) (s N : ℝ) :=
  Q.N = N ∧ Q.l = s*N ∧ Q.μ = exp (s*Q.l)

def outer (P : Region d) : Filter (Batch P) where
  sets := {D | ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ N in atTop, ∀ Q : Batch P, Matches Q s N → Q ∈ D}
  univ_sets := by
    rw [mem_ofPred_eq]
    exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ _ _ ↦ mem_univ _
  sets_of_superset h ht := by
    simp only [mem_ofPred_eq] at h ⊢
    exact h.mono fun _ hi ↦ hi.mono fun _ he A ha ↦ ht (he A ha)
  inter_sets h h' := by
    simp only [mem_ofPred_eq] at h h' ⊢
    exact (h.and h').mono fun _ hi ↦
      (hi.1.and hi.2).mono fun _ he A ha ↦ ⟨he.1 A ha,he.2 A ha⟩

theorem outer_iff {p : Batch P → Prop} :
    (∀ᶠ Q in outer P, p Q) ↔
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ N in atTop, ∀ Q : Batch P, Matches Q s N → p Q := Iff.rfl

theorem linear_exp {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ N in (atTop : Filter ℝ), b*N ≤ exp (a*N) := by
  have h : Tendsto (fun x : ℝ ↦ b*(x*exp (-a*x))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha).const_mul b
  filter_upwards [h.eventually_lt_const zero_lt_one] with x hx
  rw [neg_mul,exp_neg,←mul_assoc,← div_eq_mul_inv,div_lt_one (exp_pos _)] at hx
  exact hx.le

theorem parameters (P : Region d) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ N in atTop, ∃ Q : Batch P, Matches Q s N := by
  let T := fun s : ℝ ↦ (P.r^2/1000)*s⁻¹
  have ht : Tendsto T (𝓝[>] (0:ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (by have := P.radius; positivity)
  filter_upwards [self_mem_nhdsWithin,ht.eventually (eventually_ge_atTop
    (256*((d:ℝ)+1)*cosh 1*P.M))] with s hs hT
  have hs' : 0 < s := hs
  have ha := P.margin
  have hτ := P.short_pos
  have hα := P.gain
  have hu : Tendsto (fun N : ℝ ↦ s*N) atTop atTop :=
    tendsto_id.const_mul_atTop hs'
  have he : Tendsto (fun N : ℝ ↦ exp (s*(s*N))) atTop atTop :=
    tendsto_exp_atTop.comp (hu.const_mul_atTop hs')
  have hh (b : ℝ) : ∀ᶠ N in atTop, b*N ≤ exp (s*(s*N)) := by
    simpa only [mul_assoc] using linear_exp (mul_pos hs' hs') b
  filter_upwards [eventually_ge_atTop 1,hu.eventually (eventually_ge_atTop 1),
    he.eventually (eventually_ge_atTop 4),he.eventually (eventually_ge_atTop (T s)),
    he.eventually (eventually_ge_atTop (50/P.τ)),
    he.eventually (eventually_ge_atTop (400*P.L/(P.α*P.τ^2))),hh 1,hh (600*P.L*s/P.a)]
    with N hN hl hm ht' h₁ h₂ h₃ h₄
  refine ⟨⟨N,T s,s*N,exp (s*(s*N)),hN,hT,hl,?_,hm,by rwa [one_mul] at h₃,ht',?_,?_,?_⟩,rfl,rfl,rfl⟩
  · unfold T; field_simp
  · rw [mul_comm]
    exact (div_le_iff₀ hτ).mp h₁
  · rw [mul_comm (P.α*P.τ^2)]
    exact (div_le_iff₀ (by positivity)).mp h₂
  · rw [div_mul_eq_mul_div] at h₄
    linarith only [(div_le_iff₀ ha).mp h₄]

end Packet

end RobustWave
