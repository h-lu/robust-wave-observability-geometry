module

public import Solution.GuideSlopes

/-! A single power of the inverse scale controls discretization of all normalized samples. -/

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


variable {δ : ℝ} {a₀ : Setup d} {K : Set (Site d)} {n : ℕ}

theorem polynomial (δ : ℝ) (hK : IsCompact K) :
    ∃ n : ℕ, ∀ a : Setup d, G.Qualified δ a → n ≤ a.k →
      ∀ i z, z ∈ K → G.slope a i z ≤ a.k ^ n := by
  let X₀ := Setup d × ColumnIndex d × Site d
  let p (x : X₀) := G.Qualified δ x.1 ∧ x.2.2 ∈ K
  have hh : ∃ n : ℕ, ∀ x : X₀, p x → n ≤ x.1.k → G.slope x.1 x.2.1 x.2.2 ≤ x.1.k^n := by
    apply Packet.uniform_power (D:=p) (k:=fun x : X₀ ↦ x.1.k)
      (f:=fun x : X₀ ↦ G.slope x.1 x.2.1 x.2.2)
    intro R ht a ha hk
    exact G.slopes (a₀:=fun j ↦ (a j).1) (i₀:=fun j ↦ (a j).2.1) (z₀:=fun j ↦ (a j).2.2)
      ht hK (ha.mono fun _ h ↦ h.1) (ha.mono fun _ h ↦ h.2) hk
  obtain ⟨n,hn⟩ := hh
  exact ⟨n,fun a ha hk i z hz ↦ hn (a,i,z) ⟨ha,hz⟩ hk⟩

theorem near_sample {m₀ : ℕ} {y x : Site d} {Y : Site d → Select.Jet m₀}
    (hk : 0 < k) (hc : Convex ℝ K) (hy : y ∈ K) (hx : x ∈ K)
    (h : ∀ z ∈ K, DifferentiableAt ℝ Y z ∧ ‖fderiv ℝ Y z‖ ≤ k^n)
    (he : dist y x ≤ (k^(n+10))⁻¹) : ‖Y y - Y x‖ ≤ (k^10)⁻¹ := by
  have hd := hc.norm_image_sub_le_of_norm_fderiv_le (fun z hz ↦ (h z hz).1)
    (fun z hz ↦ (h z hz).2) hx hy
  rw [←dist_eq_norm y x] at hd
  apply hd.trans
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ k^n)).trans
  rw [pow_add,mul_inv,←mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

structure Consistent (a : Setup d) (y : Site d) : Prop where
  plain : ∀ i, ‖G.plainSample i a y -
    Select.Screen.trim LinearIsometry.id (Select.Screen.model (G.pencil a.z a.k) i)‖ ≤ 2*(a.k^10)⁻¹
  wall : fixed C.H a.z = 0 → ∀ i, ‖G.wallSample i a y -
    Select.Screen.trim U.axis.axes (Select.Screen.model (G.pencil a.z a.k) i)‖ ≤ 2*(a.k^10)⁻¹

theorem mesh (δ : ℝ) (hK : IsCompact K) (hc : Convex ℝ K) :
    ∃ m : ℕ, 10 ≤ m ∧ ∀ a : Setup d, G.Qualified δ a → m ≤ a.k →
      a.z ∈ K → ∀ y ∈ K, dist y a.z ≤ (a.k^m)⁻¹ → G.Consistent a y := by
  obtain ⟨n,hn⟩ := G.polynomial δ hK
  refine ⟨n+10,by omega,fun a hq hk ha y hy he ↦ ?_⟩
  have hp : 0 < a.k := by linarith [hq.high]
  have hh := hn a hq (by push_cast at hk; linarith)
  constructor
  · intro i
    have hd : ∀ z ∈ K, DifferentiableAt ℝ (G.plainSample i a) z ∧
        ‖fderiv ℝ (G.plainSample i a) z‖ ≤ a.k^n := by
      intro z hz
      refine ⟨?_,(le_max_left ..).trans (hh i z hz)⟩
      exact (U.full.sample_at ((G.shot false i a).wave_reg C.T).contDiffAt
        contDiffAt_const contDiffAt_const).differentiableAt (by simp)
    rw [two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (near_sample hp hc hy ha hd he) (hq.direct i))
  intro hz i
  have hd : ∀ z ∈ K, DifferentiableAt ℝ (G.wallSample i a) z ∧
      ‖fderiv ℝ (G.wallSample i a) z‖ ≤ a.k^n := by
    intro z hg
    refine ⟨?_,(le_max_right ..).trans (hh i z hg)⟩
    exact (U.face.sample_at (C.divided_reg _).contDiffAt
      contDiffAt_const contDiffAt_const).differentiableAt (by simp)
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (near_sample hp hc hy ha hd he) (hq.trace hz i))

end Guide
end Scene

end Rays

end RobustWave
