module

public import Solution.GuidePencil

/-! A joint limit in the center, inverse width and ratio of mass to inverse width, with no constraint on the order of limits. -/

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
open Divide Optics Waves Lorentz.Repair
open scoped Classical
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {r : X → ℝ} {f : ℝ × X → ℝ} {A : MassLaw d X}
  {a b z : Site d} {ξ : Vec d} {u₀ : ℝ × X} {D : Beam d}

namespace Scene
variable (C : Scene B r f A)
open Measurement
variable (U : Ortho.Basis B C.p C.o.2 C.ρ)
open Select (Pencil RayIndex ToneIndex ColumnIndex)
namespace Guide
variable {C U} (G : C.Guide U) {k m : ℝ} {i : ColumnIndex d} {j : RayIndex d} {w₀ : Bool}


structure Setup (d : ℕ) where
  z : Site d
  k : ℝ
  m : ℝ

def configure (p : Site d × ℝ × ℝ) : Setup d := ⟨p.1,p.2.1,p.2.2*p.2.1⟩
def near (C : Scene B r f A) := map (configure (d:=d))
  (𝓝 C.o ×ˢ ((atTop : Filter ℝ) ×ˢ 𝓝 (0:ℝ)))

variable (C)

theorem unpack {P : Setup d → Prop} (hh : ∀ᶠ a in near C, P a) :
    ∃ N : ℝ, 2 ≤ N ∧ ∀ᶠ z in 𝓝 C.o, ∀ k m, N ≤ k → N * |m| ≤ k → P ⟨z,k,m⟩ := by
  rw [near,eventually_map,eventually_prod_iff] at hh
  obtain ⟨q,hq,w,hw,h⟩ := hh
  obtain ⟨g,hg,t,ht,h'⟩ := eventually_prod_iff.mp hw
  obtain ⟨K,hK⟩ := eventually_atTop.1 hg
  obtain ⟨e,he,h₁⟩ := Metric.eventually_nhds_iff.mp ht
  obtain ⟨N,hN⟩ := exists_gt (max 2 (max K e⁻¹))
  simp only [max_lt_iff] at hN
  refine ⟨N,hN.1.le,hq.mono fun z hz k m hk hm ↦ ?_⟩
  have hn : 0 < N := by linarith [hN.1]
  have hp := hn.trans_le hk
  have ht : t (m/k) := by
    apply h₁
    rw [dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos hp]
    apply lt_of_le_of_lt _ ((inv_lt_comm₀ hn he).mpr hN.2.2)
    rw [div_le_iff₀ hp,le_inv_mul_iff₀ hn]
    exact hm
  simpa only [configure,div_mul_cancel₀ _ hp.ne'] using h hz (h' (hK k (hN.2.1.le.trans hk)) ht)

theorem tend : Tendsto Setup.z (near C) (𝓝 C.o) :=
  tendsto_map'_iff.mpr tendsto_fst

theorem large : Tendsto Setup.k (near C) atTop :=
  tendsto_map'_iff.mpr (tendsto_fst.comp tendsto_snd)

theorem mass : Tendsto (fun a ↦ a.m/a.k) (near C) (𝓝 0) := by
  apply tendsto_map'_iff.mpr
  exact (tendsto_snd.comp tendsto_snd).congr' (by
    filter_upwards [(tendsto_fst.comp tendsto_snd).eventually (eventually_gt_atTop (0:ℝ))]
      with a ha
    change 0 < a.2.1 at ha
    simp [configure,ha.ne'])

theorem admissible : ∀ᶠ a in near C, 2 ≤ a.k ∧ |a.m| ≤ a.k := by
  filter_upwards [(large C).eventually (eventually_ge_atTop 2),
    (mass C).abs.eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1))] with a ha hm
  have h₁ : 0 < a.k := by linarith
  rw [abs_div,abs_of_pos h₁,div_lt_one h₁] at hm
  exact ⟨ha,hm.le⟩

end Guide
end Scene

end Rays

end RobustWave
