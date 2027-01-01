module

public import Solution.Calibration

/-! The attenuation test for a single localized trajectory, with the signed band centred at σΛj³. The residual is in the original spacetime norm. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ} {P b M θ σ : ℝ} {V U : ℝ × Vec d → ℝ} {K : Set (ℝ × Vec d)}

namespace Trial
open Real Metric
variable {Ω O : Set (Vec d)} {hΩ : SmoothDomain Ω} {W G : Set (ℝ × Vec d)}
    {η Λ c r : ℝ} {x : Vec d} {j : ℕ}

structure Attenuated (hΩ : SmoothDomain Ω) (b σ P η Λ c : ℝ) (O : Set (Vec d))
    (j : ℕ) (f : Traj hΩ.admissible 1) (V : ℝ × Vec d → ℝ) : Prop where
  supp : tsupport f.field ⊆ univ ×ˢ O
  measurable : AEStronglyMeasurable V (slab (flat Ω).vol b)
  periodic : ∀ y, Function.Periodic (fun t ↦ V (t,y)) P
  signed : ∀ᵐ z ∂slab (flat Ω).vol b,
    |V z - σ*(Λ*(j:ℝ)^3)| ≤ η*(Λ*(j:ℝ)^3)
  ratio : exp (c*(j:ℝ)^2) *
    l2 (slab (flat Ω).vol b) (residual (flat Ω) (scalar V) f.field) <
      l2 (flat Ω).vol (fun y ↦ f.field (-b,y))

variable {f : Traj hΩ.admissible 1}

theorem Attenuated.mem_band (h : Attenuated hΩ b σ P η Λ c O j f V)
    (hσ : σ = 1 ∨ σ = -1) (hl : θ*M ≤ (1-η)*Λ*(j:ℝ)^3)
    (hu : (1+η)*Λ*(j:ℝ)^3 ≤ M) : V ∈ band (flat Ω) b θ σ M := by
  refine ⟨h.measurable,?_⟩
  filter_upwards [h.signed] with z hz
  rcases hσ with rfl|rfl <;> rw [abs_le] at hz <;> constructor <;> linarith

theorem Attenuated.transfer (h : Attenuated hΩ b σ P η Λ c O j f V)
    (hp : 0 < P) (hb : 0 < b) (hM : 0 < M) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (hσ : σ = 1 ∨ σ = -1) (hl : θ*M ≤ (1-η)*Λ*(j:ℝ)^3)
    (hu : (1+η)*Λ*(j:ℝ)^3 ≤ M) (ho : O ⊆ Ω)
    (hw : RelOpen (J b ×ˢ (flat Ω).D) W) (hd : Disjoint W (J b ×ˢ O))
    (G : Set (ℝ × Vec d)) {a : ℝ}
    (he : 2*a ≤ c*(j:ℝ)^2) (hs : 2*trialScale hΩ.admissible b M 1 ≤ exp a) :
    ∃ U ∈ band (flat Ω) b θ σ M, EntirePeriodic P U ∧
      (a : EReal) ≤ ENNReal.log (price (XEstimate (flat Ω) b W (scalar U))) ∧
      (a : EReal) ≤ ENNReal.log (price (EEstimate (flat Ω) b W G (scalar U))) := by
  have hi : O ⊆ interior (flat Ω).D := by
    change O ⊆ interior (closure Ω)
    rwa [hΩ.interior_closure]
  have hf := f.off_of_support h.supp hi hw hd
  refine Traj.periodic_prices (hΩ := hΩ) hf G hp hb hM hθ hσ h.periodic (h.mem_band hσ hl hu)
    (lt_of_le_of_lt ?_ h.ratio)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (l2_nonneg _ _)
  apply le_trans _ (exp_le_exp.mpr he)
  rw [two_mul,exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith [exp_pos a]) (exp_pos _).le

end Trial

end RobustWave
