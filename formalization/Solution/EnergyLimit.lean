module

public import Solution.MassLimit

/-! Limiting observation integrals in the energy topology for every trace satisfying the frozen Green identity. -/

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

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {hB : Admissible B} {b s t M : ℝ} {w q : ℝ × X → Vec n}
    {A : Potential X n} {v : ℝ → (X → Vec n) → ℝ}
    {U P F : ℝ → Lp (Vec n) 2 B.vol} {Z Y : ℝ → H₀ hB n}
local notation "L" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
local notation "H" => H₀ hB n
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)
open Core

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)

local notation "μ" => slab B.vol b
local notation "ν" => slab B.area b
open Traj
namespace Lorentz
variable {g : ℝ × X → ℝ} {k : ℝ × X → Vec n} {W₀ G₀ : Set (ℝ × X)}

set_option maxHeartbeats 600000 in
theorem limit_energy (hB : Admissible B) (hb : 0 < b) (hV : InBall B b M A)
    (hM : 0 ≤ M) (h : Energy B b A w q g) (hk : NormalTrace B b A w q k) :
    ∃ f : ℕ → Traj hB n, (∀ R, Tendsto (fun j ↦ mass B b true (f j).field R)
        atTop (𝓝 (eMass B b w q g R))) ∧
      (∀ R S, Tendsto (fun j ↦ cost B b true R S M (f j).field)
        atTop (𝓝 (eMass B b w q g R + l2 ((ν).restrict S) k^2))) := by
  have := hB.volumeFacts.finite
  obtain ⟨Y,P,F,hY,hP,hF,he⟩ := h.hilbert hB hV hM
  have hE : EnergySystem hB b Y P F := ⟨hY,hP,hF.toWeakSystem⟩
  obtain ⟨f,hy,hp,hf,hn⟩ := hE.approximate hb
  have hw (j) := (hB.cont_path (f j).reg.continuous b).1
  have ht (j) := (hB.cont_path (dt_reg (f j).reg).continuous b).1
  have hg (j) := (hB.cont_path (hB.gradLength_continuous (f j).reg) b).1
  have hl := slab_limit hw h.1.1.1 (p₁ := fun j ↦ H₀.value hB n ∘ (f j).Y) (fun j t _ ↦ by
      rw [Function.comp_apply,Y_val]
      exact ((f j).U_ae t).symm) hF.repr
    ((H₀.value_lip hB n).uniformContinuous.comp_tendstoUniformlyOn hy)
  have hq := slab_limit ht h.2.1.1 (fun j t _ ↦ ((f j).P_ae t).symm)
    (fun t h' ↦ (he t h').1) hp
  have hm := slab_limit hg h.1.2.1.1 (p₁ := fun j ↦ H₀.len hB n ∘ (f j).Y)
    (q₁ := H₀.len hB n ∘ Y) (fun j t _ ↦ by
      rw [Function.comp_apply,Traj.Y,H₀.len_embed]
      exact (atTime hB n t (f j)).len_ae.symm)
    (fun t h' ↦ h.1.len_ae h' (hF.repr _ h'))
    ((H₀.len_lip hB n).uniformContinuous.comp_tendstoUniformlyOn hy)
  have hR (R) : Tendsto (fun j ↦ mass B b true (f j).field R)
      atTop (𝓝 (eMass B b w q g R)) := by
    simp_rw [mass_energy]
    exact (((restriction_limit hw h.1.1.1 hl R).pow 2).add
      ((restriction_limit ht h.2.1.1 hq R).pow 2)).add
      ((restriction_limit hg h.1.2.1.1 hm R).pow 2)
  have heq := hk.unique (hE.trace hb (fun t h' ↦ (he t h').1) hV
    h.1.1.1 hF.repr hF.applied) hB (by linarith)
  have hc (j) := hB.traceD_memLp (f j).reg b
  have hs : Tendsto (fun j ↦ l2 ν (traceD B (f j).field-k)) atTop (𝓝 0) := by
    refine (tendsto_iff_dist_tendsto_zero.mp hn).congr fun j ↦ ?_
    exact (l2_dist (hc j).coeFn_toLp.symm heq).symm
  refine ⟨f,hR,fun R S ↦ ?_⟩
  simp_rw [cost,mass_wall]
  simpa only [add_zero] using ((hR R).add ((restriction_limit hc hk.1 hs S).pow 2)).add
    (defect_limit hF hV h.1.1.1 hM hf hl)

end Lorentz

end RobustWave
