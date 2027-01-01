module

public import Solution.WallControl

/-! Local Carleman inequality with a measured trace, and a zero trace coefficient on unmeasured patches. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w : ℝ × X → Vec n} {A : Potential X n}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
namespace Lorentz
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

local notation "μ" => slab B.vol b
local notation "ν" => slab B.area b

variable {F E₀ G₀ A₀ : Set (ℝ × X)}
  {C : Contact B b E₀ F z}

variable {χ : SmoothBumpFunction (Iₛ d) z}

namespace WallControl
variable (R : WallControl C G₀ χ)

theorem flux (hB : Admissible B) (hg : MeasurableSet G₀) (ha : Reg d a)
    (hw : ∀ t, ∀ x ∈ frontier B.D, a (t,x) = 0) (hs : 0 ≤ s)
    {L : ℝ} (hL : ∀ x ∈ J b ×ˢ B.D, C.φ x ≤ L) :
    R.R*(∫ x, wt s C.φ x * traceD B (cut χ a) x^2 ∂slab B.area b) ≤
      R.R * (Real.exp (2*L*s)*wallMass B b G₀ a) := by
  by_cases h : R.R = 0
  · simp [h]
  apply mul_le_mul_of_nonneg_left _ R.nonneg
  have : IsFiniteMeasure B.area := hB.2.2.2.2.2.2.2.1
  unfold wallMass
  rw [← integral_indicator hg,← integral_const_mul]
  refine integral_mono_ae (weighted_trace_int hB b s (cut_reg χ ha) C.pos.reg)
    (((trace_sq_int hB b ha).indicator hg).const_mul _) ?_
  filter_upwards [slab_support b isClosed_frontier.measurableSet hB.area_ae] with x hx
  by_cases hx' : x ∈ tsupport χ
  · have hb' : C.φ x ≤ L := hL x ⟨hx.1,hB.frontier_sub hx.2⟩
    have he : e s (C.φ x)^2 ≤ Real.exp (2*L*s) := by
      rw [e,sq,← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hb' hs])
    rw [indicator_of_mem (R.measured h x hx' hx.2),cut,trace_mul B χ.contMDiff ha]
    have hz : a x = 0 := hw _ _ hx.2
    rw [hz,zero_mul,add_zero,mul_pow]
    exact mul_le_mul he (mul_le_of_le_one_left (sq_nonneg _) (sq01 ⟨χ.nonneg,χ.le_one⟩))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.exp_pos _).le
  have he : cut χ a =ᶠ[𝓝 x] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx'] with y hy
    simp [show χ y = 0 from hy]
  rw [trace_zero B he]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
  exact mul_nonneg (Real.exp_pos _).le (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)

theorem weighted_eq (hB : Admissible B) (hφ : Reg d φ) (ha : Reg d a) (b s : ℝ) :
    (∫ x, weighted B s φ a x ∂slab B.vol b) = principal B b s φ a := by
  have h1 := (N_int hB b s hφ ha).const_mul (s^3)
  have h2 := (D_int hB b s hφ ha).const_mul s
  rw [principal,N,D,← integral_const_mul,← integral_const_mul,← integral_add h1 h2]
  apply integral_congr_ae
  filter_upwards with x
  rw [weighted,wt]
  ring

theorem local_bound (hB : Admissible B) (hb : -b ≤ b) (hg : MeasurableSet G₀)
    {L : ℝ} (hL : ∀ x ∈ J b ×ˢ B.D, C.φ x ≤ L)
    (hs : 0 ≤ s) (hk : C.K ≤ C.c*s)
    (ha : Reg d a) (hw : ∀ t, ∀ x ∈ frontier B.D, a (t,x) = 0) :
    C.c/(1+C.K)*principal B b s C.φ (cut χ a) ≤
      2*N B b s C.φ (box B (cut χ a)) + 2*s*R.R*(Real.exp (2*L*s)*wallMass B b G₀ a) := by
  have hh : tsupport (cut χ a) ⊆ tsupport χ := tsupport_mul_subset_left
  have h := C.pos.scalar hB hb (cut_reg χ ha) (fun t x hx ↦ by simp [hw t x hx])
    (hh.trans R.supp) (fun x hx ↦ C.time x (R.supp (hh hx))) (fun x hx ↦ R.bound x (hh hx)) hs hk
  rw [weighted_eq hB C.pos.reg (cut_reg χ ha)] at h
  refine h.trans (add_le_add le_rfl ?_)
  rw [mul_assoc (2*s),mul_assoc (2*s)]
  exact mul_le_mul_of_nonneg_left (R.flux hB hg ha hw hs hL) (by positivity)

end WallControl
end Lorentz

end RobustWave
