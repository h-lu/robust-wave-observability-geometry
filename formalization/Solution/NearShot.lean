module

public import Solution.SentCompatibility

/-! The transmuted Cauchy data converge uniformly on a polynomially short interval around each launch time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Transmute
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ → E}
variable {M T : ℝ} {ρ : Transmute.Window}

def launchFilter : Filter (ℝ × ℝ) :=
  comap Prod.fst atTop ⊓ 𝓟 {z | |z.2| ≤ (z.1^8)⁻¹}

theorem launch_iff {p : ℝ × ℝ → Prop} :
    (∀ᶠ z in launchFilter, p z) ↔ ∀ᶠ n : ℝ in atTop, ∀ t, |t| ≤ (n^8)⁻¹ → p (n,t) := by
  rw [launchFilter,Filter.eventually_inf_principal,Filter.eventually_comap]
  constructor
  · exact fun h ↦ h.mono fun n hn t ↦ hn (n,t) rfl
  intro h
  filter_upwards [h] with n hn z hz ht
  subst n
  exact hn z.2 ht

theorem launch_large : Tendsto Prod.fst launchFilter atTop :=
  tendsto_comap.mono_left inf_le_left

def pairAt (u : ℝ → E) (t : ℝ) := (u t,deriv u t)

theorem move_limit (h : Room M T) (hρ : ρ.rOut ≤ M) (c : Bool)
    (hu : ContDiff ℝ ∞ u) (k : ℕ) (hk : k ≤ 1) :
    Tendsto (fun z : ℝ × ℝ ↦ iteratedDeriv k (send ρ c T z.1 u) z.2 -
      iteratedDeriv k (send ρ c T z.1 u) 0) launchFilter (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := h.send_bound hρ c hu (k+1)
  have ht : Tendsto (fun z : ℝ × ℝ ↦ C / z.1) launchFilter (𝓝 0) :=
    tendsto_const_nhds.div_atTop launch_large
  apply squeeze_zero_norm' _ ht
  rw [launch_iff]
  filter_upwards [hc,eventually_ge_atTop (1:ℝ)] with n hb hn t h'
  have hn' : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hm : (n^8)⁻¹ ≤ M := (inv_le_one_of_one_le₀ (one_le_pow₀ hn)).trans h.size
  let a := send ρ c T n u
  have ha := send_smooth ρ c h.pos n hu.continuous
  have hd : Differentiable ℝ (iteratedDeriv k a) :=
    by
      interval_cases k
      · rw [iteratedDeriv_zero]; exact ha.differentiable (by simp)
      rw [iteratedDeriv_one]; exact (contDiff_infty_iff_deriv.mp ha).2.differentiable (by simp)
  have hf (r : ℝ) (hr : r ∈ Icc (-M) M) : ‖deriv (iteratedDeriv k a) r‖ ≤ C*n^(k+1+2) := by
    rw [←iteratedDeriv_succ]
    exact hb r (abs_le.mpr hr)
  have hh := (convex_Icc (-M) M).norm_image_sub_le_of_norm_deriv_le
    (fun r _ ↦ hd r) hf (abs_le.mp (by rw [abs_zero];exact zero_le_one.trans h.size))
    (abs_le.mp (h'.trans hm))
  rw [sub_zero,Real.norm_eq_abs] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left h' (by positivity)).trans ?_)
  rw [←div_eq_mul_inv,div_le_div_iff₀ (by positivity) hn',mul_assoc,←pow_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (by omega)) hC.le

theorem pair_limit [CompleteSpace E] (h : Room M T) (hρ : ρ.rOut ≤ M) (c : Bool)
    (hu : ContDiff ℝ ∞ u) :
    Tendsto (fun z : ℝ × ℝ ↦ pairAt (send ρ c T z.1 u) z.2) launchFilter
      (𝓝 (separate (u 0) c)) := by
  have h₀ := move_limit h hρ c hu 0 (by decide)
  have h₁ := move_limit h hρ c hu 1 (by decide)
  simp only [iteratedDeriv_zero,iteratedDeriv_one] at h₀ h₁
  have hc := (h.shot_limit hρ c hu.continuous).comp launch_large
  have hd : Tendsto (fun z : ℝ × ℝ ↦ shot (!c) (send ρ c T z.1 u)) launchFilter (𝓝 0) :=
    tendsto_const_nhds.congr fun _ ↦ (shot_other _ _ h.pos _ hu.continuous).symm
  cases c
  · simpa [pairAt,separate,shot,Function.comp_def] using (h₀.add hc).prodMk_nhds (h₁.add hd)
  simpa [pairAt,separate,shot,Function.comp_def] using (h₀.add hd).prodMk_nhds (h₁.add hc)

end Recovery

end RobustWave
